import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103013__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffffffff0f00000a0a0000000000000fffffffff0f00000a0a0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffcccc0000ff00000000000000ffffffffcccc0000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff0f0f000ff00000000000000fffffffff0f0f000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffffcfc0000a0a0000000000000fffffffffcfc0000a0a0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffff0f0f000ffa0000000000000fffffffff0f0f000ffa0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcfcf000ff00000000000000fffffffffcfcf000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffcfcf000ffa0000000000000fffffffffcfcf000ffa0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_117
def pairsG : List (Nat × Nat) := [(20, 84), (21, 53), (21, 85), (32, 96), (33, 97), (36, 100), (37, 53), (37, 101), (48, 112), (49, 53), (49, 113), (52, 53), (52, 116), (64, 96), (65, 97), (68, 84), (68, 100), (69, 85), (69, 101), (80, 84), (80, 112), (81, 85), (81, 113)]
def r1sG : List Nat := [20, 21, 21, 32, 33, 36, 37, 37, 48, 49, 49, 52, 52, 64, 65, 68, 68, 69, 69, 80, 80, 81, 81]
def r2sG : List Nat := [84, 53, 85, 96, 97, 100, 53, 101, 112, 53, 113, 53, 116, 96, 97, 84, 100, 85, 101, 84, 112, 85, 113]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [76025571923040, 75957120884820]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc9f54962
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000000cc000000cc000300030003000300030003000300030cc00cc0000000000cc00cc000000030000000300000003000000030000088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0f838798e7003ff000601f3236b7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3d4fa3af9ae7aafff4aa691f3276b7ff5bd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 82), (24, 56), (26, 58), (26, 90), (32, 96), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (48, 112), (50, 58), (50, 114), (64, 96), (66, 82), (66, 98), (72, 104), (74, 90), (74, 106), (80, 82), (80, 112), (88, 90), (88, 120)]
def r1sG : List Nat := [18, 24, 26, 26, 32, 34, 40, 40, 42, 42, 48, 48, 50, 50, 64, 66, 66, 72, 74, 74, 80, 80, 88, 88]
def r2sG : List Nat := [82, 56, 58, 90, 96, 98, 56, 104, 58, 106, 56, 112, 58, 114, 96, 82, 98, 104, 90, 106, 82, 112, 90, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [81544690677856, 46292404428856, 81476237942866]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f03c0fce03ce0db32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab7ff6f4bd4fce17ce5db32dffeab9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (20, 84), (24, 56), (28, 60), (28, 92), (32, 96), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (48, 112), (52, 60), (52, 116), (64, 96), (68, 76), (68, 84), (68, 100), (72, 76), (72, 104), (80, 84), (80, 112), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 20, 24, 28, 28, 32, 36, 40, 40, 44, 44, 48, 48, 52, 52, 64, 68, 68, 68, 72, 72, 80, 80, 88, 88]
def r2sG : List Nat := [76, 84, 56, 60, 92, 96, 100, 56, 104, 60, 108, 56, 112, 60, 116, 96, 76, 84, 100, 76, 104, 84, 112, 92, 120]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [57296009584696]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe0f03c0f6601e740eccb7ff8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x154ffecf13d4f664be755eccb7ffd573
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (20, 84), (21, 53), (21, 85), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (48, 112), (49, 53), (49, 113), (50, 114), (51, 55), (51, 115), (52, 53), (52, 116), (54, 55), (54, 118), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (80, 82), (80, 84), (80, 112), (81, 83), (81, 85), (81, 113)]
def r1sG : List Nat := [18, 19, 20, 21, 21, 22, 23, 23, 32, 33, 34, 35, 36, 37, 37, 38, 39, 39, 48, 49, 49, 50, 51, 51, 52, 52, 54, 54, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 80, 80, 80, 81, 81, 81]
def r2sG : List Nat := [82, 83, 84, 53, 85, 86, 55, 87, 96, 97, 98, 99, 100, 53, 101, 102, 55, 103, 112, 53, 113, 114, 55, 115, 53, 116, 55, 118, 96, 97, 82, 98, 83, 99, 84, 100, 85, 101, 86, 102, 87, 103, 82, 84, 112, 83, 85, 113]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [78233218667104, 78164767629396, 89160085230164, 56175241748533, 42980934311989, 78285026713682, 77198133507424, 76025605608032]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1abb4e4c
  | 5, 0 => 0xa2d2fa1a77b686ef5c2e7e7a50c7b1f1186848d8
  | 6, 0 => 0xff3818ebfee325e5eda32f29e8643f11e1bfe3c0d3ddc970b929b71d64980b2960f6a6644678287543da4d091b195de4
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000a000a000a000a0f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccff000000ff000000aa000000aa0000ff00ff0000000000ff00ff00000000fc000000fc000000fc000000fc0000a000a000a000a000a000a000a000a0ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff000000ff000000ff000000ffaa000000aa000000aa000000aa0000f0000000f0000000f0000000f00000aa00aa0000000000aa00aa00000000ff00ff0000000000aa00aa00000000fc00fc00fc00fc00fc00fc00fc00fcaa00aa00aa00aa00aa00aa00aa00aaff000000ff000000ff000000ff0000
  | 0, 2 => 0xff00ff00ff00ff00aa00aa00aa00aa0f000f000f000f000f000f000f000f00000000ff00ff0000000000ff00ffff00ff00cc00cc00ff00ff00cc00cc5500550055005500550055005500550000000000000000ff00ff00ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x83156051a141028c4648146829c0a3314805
  | 6, 0, 0 => 0x1a0c5a818682a6806418a9981a434192061a0c5881a03418a961a1464818662a5e061a0c57018683142061a1a5481868315806
  | 7, 0, 0 => 0x68315206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fc000360d803fc0f03f0fc03c3cce38ce3fc0000d800da00000fffff0000000fe000ff0330000360d8fffff0000000
  | 0, 1 => 0x3fff003ff00e00000d800da00000f0000fc000000db6a00000000db6a0003ffcfe3fcffe33320db6adafc000ffc00ff
  | 0, 2 => 0xfffff0db6adafc03f0fc0f03fffff00000ff03c3cfffffe31cccdf24952500000fffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4bfc0f4bf0fc4bfc0f4bf0fc27c3cce38ce3fd554ffd20ff92aabfffff486d554fe920ff4330054b60d8fffffab6dfb7
  | 0, 1 => 0x2aab002df00e11105d920da49540f4920fc822225db6a4892aabfffff486fffcfebfcffe33325db6adafd554ffd20ff
  | 0, 2 => 0xffffffffffffb403f0b40f036d55400000b7b7ebffffffeb1cccda249525000005492048
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x2de9d766
  | 6, 0 => 0xb6e2ddb366c2c4d155bc3de24c026c32
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x84100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (20, 84), (21, 53), (21, 85), (24, 56), (25, 57), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 97), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (52, 53), (52, 60), (52, 116), (64, 96), (65, 97), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (72, 76), (72, 104), (73, 77), (73, 105), (80, 84), (80, 112), (81, 85), (81, 113), (88, 92), (88, 120), (89, 93), (89, 121)]
def r1sG : List Nat := [12, 13, 20, 21, 21, 24, 25, 28, 28, 29, 29, 32, 33, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 49, 52, 52, 52, 64, 65, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 80, 80, 81, 81, 88, 88, 89, 89]
def r2sG : List Nat := [76, 77, 84, 53, 85, 56, 57, 60, 92, 61, 93, 96, 97, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 56, 112, 53, 57, 113, 53, 60, 116, 96, 97, 76, 84, 100, 77, 85, 101, 76, 104, 77, 105, 84, 112, 85, 113, 92, 120, 93, 121]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [76060067903584, 76249379977292, 57296026427704, 45462718860384, 54070506441784, 97981914505292, 75991734302796, 54002121990197, 96946493404512, 49603740459064, 75991615037524, 44358912265312]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 16
  | 6 => 95
  | 7 => 37
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff7ce285fc367617f72cfdefeb983521d6fdc698d0d828cec69fc35eb7c059446b3cfc8866402034510bc25321aca305209632ac19b321081791ba4f0f7abb98
  | 6, 0 => 0xa22344f89ff5a5989ed4e4ef9d952cbd96848029959baac09245cfde8dcf156789d5874f85f13fbb833815697df7bdbe7d9a8d1279928129765548d273bf584e736902b5731587a7721698876fd08d8f6f59a2026ea831c66bbe56de69a64ff8663b838f5eb15bd05b719aa55a72ab8559add75b56afb06e563e2980520262f648ea592447966a0c458b199e44bcb20b4419f04b3cc3300e3beb15943b42634e37f8dfdc345f24ad3312b0312c07dfb32b192e342516073024a8426a1b4021d01a3d0cf51835ab3a1818d50e101876130f7abb980ea60ebf08930b1b06a8ad42062260c705e6eda104bc618504958a0f03ba8b1f03616de7026af8bf00cc62f9
  | 6, 1 => 0xfeaf2b45fbe9fb57fa0dd59ef56a379cefff03b6eca01d7ce269e89ce04a872ddc29082cdad52ea2d7ca5fdad61221bdd50c7ed5d0bfe6c2ce189fc0cae32824c104253fbdc46414bcc574f4bbf9d0d5b90aa342b5cae217b59ad30ab4cbf2f7b4552c65b1657212ae2f43c7ac5baa68ab927ca7a455e3d3a418ba4d
  | 7, 0 => 0xfe062aa8f476c5d5f36265a2f2c48082f0d71c25f0619e8fd61221bdce189fc0cdd223a0c3e03a50bdf27411bcf88b7eaed23dd2ab927ca7aa938d87a916c3b2a3933c6aa22344f89b78a8688b6345508b1f343282fe92577f48a6dc73bf584e7225d74b68cbee9b66f7d17c62c57de85d899d495588ceb150560ced4962669d328aca9e2b929a8120e0c8c41a9e14f313fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccf3330000333300003322000033220000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033003300330033003300330033003300c0c0c0c0c0c0c0c080808080808080833333333333333330000000000000000
  | 0, 1 => 0x808080808080808080808080808080833333333303030300000000000000000c0c0c0c0c0c0c0c080808080000000003030303030303031313131313131313cccccccccccccccc808080808080808303030303030303000000000000000000000cccc0000cccc0000cccc0000cccf0303030303030303020302030203020
  | 0, 2 => 0xcccccccc00000000cc88cc88000000033003000330030003300300033003000c0c00000c0c00000c0c00000c0c0000222222222222222222222222222222220000000000000000cccccccccccccccf030303030303030202000002020000000cc00cc00cc00cc00cc00cc00cc00ce0202020303030302020202030303030
  | 0, 3 => 0x8888cccc8888cccc8888cccc8888cccf3223322330033003322332233003300ccccccccc0c0c0c0ccccccccc0c0c0c30303030000000003030303000000000444444440000000044444444000000033333333000000002222222200000000cc88cc8800000000cc88cc88000000033330000333300003333000000000000
  | 0, 4 => 0xccccccccccccccccc0c0c0c0c0c0c0c00000000000000001111111111111111444444444444444444444444444444473333333333300003333000033330000c8c8c8c8c8c8c8c8888888888888888b3223322332233223322332233223322888800008888000088880000888800022222222333333332222222233333333
  | 0, 5 => 0xcc80cc80cc80cc80cc80cc80cc80cc823232323232323232323232323232323cccccccccccccccccc88cc88cc88cc8b33333332222222222222222222222220c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333030333330303333303033333030cccccccccccccccccccccccc000000033333333000000000000000000000000
  | 0, 6 => 0xcc88cc00cc88cc00cc88cc00cc88cc033333333333300003333333333330000cccc000000000000cccc0000000000022222222000000002222222200000000cccc0000c0c00000cccc0000c0c000033333300333333003300330033003300cccccccccccccccc888888888888888b3333333333333332222000022220000
  | 0, 7 => 0x888888888888888b3220000332200003322000033220000c0c0c0c0c0c0c0c0c0c0c0c0000000033333333333333332222222200000000cccc0000cccc000088880000888800033333333000000003333000000000000c0c0c000c0c0c000c0c0c000c0c0c0033332222333322222222222222222222
  | 0, 8 => 0xcccccccccccccccccccc0000cccc00033330000333300000000000000000000c080c080c080c080c080c080c080c0833333333330033003300330033003300404040404040404040404040404040433300000333000003330000033300000c0c0c0c0c0c0c0c0c0c00000c0c000000110011001100110011001100110011
  | 0, 9 => 0xcccc8888cccc8888cccc8888cccc888b3333300333333003333330033333300ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc33333333222222223333333322222222c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb3333333330033003333333333003300444400004444000044440000444400033333333303030303030303030303030
  | 0, 10 => 0x33333333333333333300330033003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x65c10500a10b152801498406080a8406089005080c09100a0c1100e01420304400284060878e5080c10d00a1018218014203042c528404044805080c10800a0c1010e0142060414028406080805
  | 6, 0, 0 => 0x26101820a9582240414a006080829f1201820304151806001018202014e840608780626101a2041582020a84480606082a00e0182030414f806080cf020a018e830470a006080c105360182030414d006080cc820a0182180414a006
  | 6, 0, 1 => 0x80c105600182035e082806080c1055c0182020a944806080d6820a0181820a943806080c1055801820328ac8806080c10f0029822a0454a0060888105120194830414a28606881050e018203049ca0a6080c1054c0182030414a0e6
  | 6, 0, 2 => 0x80c105760189840614a116080c28f220181ba0414a006080c139280182030415c006080db820a0182030ac488066cd41052801820304d15806261018228ad8203043d5806080c105020182330414a006080d9052801820304c55806
  | 6, 0, 3 => 0x80c105620182030504a006080c105800182052844480626101820ad181852844380626101820a3d898406082bf626101820ac5820228ac4806080df020a01818228ac3806080c13d280182030415e006080c2b42201820304515806
  | 6, 0, 4 => 0x80c131020182020ad048062610105282582020a3c4806080c2a1220181820ad03806260c105281d820304162806060828f0e0182020ac44806080e205280182030416180606082b10e01898406082946080c121560182420414a006
  | 6, 0, 5 => 0x1820a843806080c105400182030a948806080c12e5601820304164806080c11402018203049558060414a090e01898406082a16080c148280182470414a46608082941201820304145806080d102560181820a503806
  | 7, 0, 0 => 0x6c101820a50038406082b12801c0040608a2b00c742030414a007080c1052801438407341052801c2030414a0900e101820a70a00752101820a5003cc080c1052801c2030414a008ce0020304152806080c1052a500380080d1020a018203052c29400f282030414a007
  | 7, 0, 1 => 0x91c1820a5003800808294120180030414a0700c127030414a00700101820a50030406082945601c984060829400e002030415a006004c2030414a300080c1051e018203049c29400e115030414a00700101820ac4030406082940029c0040614a1100c101820a503807
  | 7, 0, 2 => 0x101a20414a00700101820a84030407401052801c24f060829400e101b50414a007
  | 8, 0, 0 => 0x2030414a006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff000007ffff0001c0007f8000fce0f0e79f00000fffff800ff000ff0007fcf0f0000ff07e3000fc00c0c61afffff00000000
  | 0, 1 => 0xe000c0c61a000fc00000000000fc00c0c000fff03ff3f39e5fffff00c0c61a000fc0000000000fff00fff803000fc00f0c79b
  | 0, 2 => 0x1cffd000f000000f007e300000e000079cccce21cccd65a00000ffffffff000fc000006180f0ffff00f81c000fc00c0c79f
  | 0, 3 => 0xccfff1cfffe5bf0f001cffd7e3000fcffffff9f00000e0f0e00000000e3332800000001cccd000000001cffd000ff000ff000000
  | 0, 4 => 0xfffffe0f0e79f00000e33329a53331de33329a5ff000ff0007fccccfe1cccd65afcfe21cffd7fbcc0001c000658fffff1cccd7ff
  | 0, 5 => 0xf0fe000ffc7fbfffe31fcfde7afffff1cffd7fbccce21cccd65afff031f0f1860ff0fcfff0e7ffffffffffff8000000000000000
  | 0, 6 => 0xfcf001cff07fbff000fffffffc00000ff000000000001cccd00000000ff00079cfff0000ff07e3fffff1cccd65afffff1c000658
  | 0, 7 => 0x1cccd65afc0001c0007f8000fce0f0e000fffff1cccd000ff0001c00065800000ff00000000000e0f0079fffce21cccd65a
  | 0, 8 => 0xfffffff0007fcff00000000000000e000f0c79bf0f0000ff07e30001ce0302185f0000e00007fc000fce000079c0301de3002804
  | 0, 9 => 0xffce2ffccd7fefff00ffff07fff0ffce0ffe7ffccce2fffffe5acccfefcfcf7dff0f00ffffffe333000e30001a4000fce0f0e79f
  | 0, 10 => 0xfffff00ff07e3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5556c00000517ff048ff5547fc555fce4f0e79faaa93fffffae8ff048ff5547fcf0f2449ff07e3555fca4e0e71ffffff92aabd17
  | 0, 1 => 0x444e024c0c61afffff92aabd17555fca4e0e71faaa035b1f18e0fffffb6eaff1f555fc80a0a51700fb700aab803555fce4f0e79f
  | 0, 2 => 0xaaa93fffffae8f052449f507e355048e450479cccce23cccd65a000006d5542e8555fca4e0e71f0f0dbb600f81c555ec24c0c71f
  | 0, 3 => 0xccff73ceefe5bf8fa67dffd7ebfffffffffffff00090e4f0e28822211c33328a0aaa93beeefa48a8a827dffd2e8ff048ff5547fc
  | 0, 4 => 0xffffff6faff9f00000411100a03331dc33329a5ffadbfffffffcdddfebcecf75ffcfe67dffd7fbcc0403c444658dddee3cccd75f
  | 0, 5 => 0xf4fe46dffc7fbeeee33fcfde7afffffffffffffeeef3beeefe5aaaa031b0f1860ff5fcfff5e7fffffffffffffffaaa9392aab800
  | 0, 6 => 0xfcf647dff47fbffadbfffffffcaa000ff5542e8888823cccd248ff048ff5547fcfff6cdbff07f7fffffbeeeff5ffffffbeeeff5f
  | 0, 7 => 0x2c444248fc0407d5547f8555fce4f0e79ffffffbeeeff5fff048be44475caaa93fffffae85556ce4f0479fffceabeccd75e
  | 0, 8 => 0xfffffffffffffff04892000514545e464f0c79bfafb7dbffbfe31111cc0302185f5048ed5547fc555fce4f0e79f0301982002804
  | 0, 9 => 0xffceaffddd7fefff6cffff47fff5ffcedffe7ffeeef3fffffefadddfefcfcf7dffafb7ffffffeb33008c31101a4ffffff6faff9f
  | 0, 10 => 0xfffffdbffbff7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 81 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 81 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 81 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 81 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 40
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x6e99d7ee6e17243b
  | 6, 0 => 0xf476c5d5f13fcd1be863d3c4dbd7da04cc8fa5d9c3e03a50c3c59946c31272d4bff9652cb71e4c67b598b56baed23dd2abdaa921ab643628aa938d87a61cd310a07f801a96a7afdc954d41448b63455081c111387e417bfd7831bc0d6fc6b7e66b6a8dd46643892346e10234366eb9de34ca3c1f328aca9e3178ef1d22abcf352253daa820e0c8c42034d4b71c61309212a98a231282103b0b3484ef0656eec8
  | 7, 0 => 0xd19c27b9cccb028590b8d5e99041d7e28bf79fb687b8ef6b459f7b623979f2f73012a4f719fc30e90fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8410084100
  | 6, 0 => 0x100001000010000100001000000000100001000010000100001000000000000001000010000000000000010000100001000000000100000000000000000000000010000100001000010000100001
  | 6, 1 => 0x100001000000000100000000010000100001
  | 7, 0 => 0x100000000000000100001000010000000001000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 95 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 95 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 37 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 37 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (18, 82), (20, 84), (22, 86), (24, 56), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 98), (36, 100), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 96), (66, 82), (66, 98), (68, 76), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (72, 104), (74, 78), (74, 90), (74, 106), (80, 82), (80, 84), (80, 112), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 14, 18, 20, 22, 24, 26, 26, 28, 28, 30, 30, 32, 34, 36, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 64, 66, 66, 68, 68, 68, 70, 70, 70, 72, 72, 74, 74, 74, 80, 80, 80, 88, 88, 88]
def r2sG : List Nat := [76, 78, 82, 84, 86, 56, 58, 90, 60, 92, 62, 94, 96, 98, 100, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 96, 82, 98, 76, 84, 100, 78, 86, 102, 76, 104, 78, 90, 106, 82, 84, 112, 90, 92, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [59503656329272, 97058917862484, 96946508943968, 59572376325176, 77095572627532, 81493484920914, 81544756350048, 57364762743352, 77095438409812, 50707630809144, 44358929370208]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 4
  | 5 => 19
  | 6 => 110
  | 7 => 38
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb444a10d4638c17401ff17d1001c82e4
  | 5, 0 => 0xd7390231cd679d4dbba7681dbb6c588dba4e331db86dc145b15412abac8920eb660939bd538a5f414825ce703532ff623189214a2c45f2672b56262b1e8043650808a9e1066c544205cfe87d
  | 6, 0 => 0x8870eb7688224fa4818f51a67cb635c97cb03c9e7bebb8af77c76deb721a0e6b700b8ad56be170976554d610641f764d63b46ff862e1810160b214fe606222845de93095576f6dfb5204903b4c3355634b190a204900c2cb47d0e34d46c0ecab4683e52e449e8a5c431dcaf93f58c65f3e29456d3a9f44d437c11af0365b989035b0a3a6321fc6b130d29d682f2285752e716b0e2ded25b22d59dd0c2cc3c19827a84fda24ddc6892489d575233de51b2208855820b6c2f51ef64d291e7f40b41a44a5821756431316aba0df154a00fa1361871f10cc2e1b0bd32a630b71a2b90813ade30794ed70065f8dad055a1b15052925b20474f48802df5a1b0114de3f
  | 6, 1 => 0xfdfd1678fc4a5fa1fb022fcef966e2b4f8bc6304f77c9c79f3f8209ef14685faef1d8f74edf4cfaeeb7dfa62eb478e99e7da82bae630d416e28b4b38e20582fbe1c87bdce0d02338d6936ff5d55e1032d53f521ed2f2f7e6d24bfe9bc349234bc0e5ddb8b9965a73b6213bcdb2850204affe837bae5a0ed7ade52d54adb1ba19abe7c392aab263cfa9922db2a419e3219d7f67659482782b941b81309406effe93a27af1919ac70b90e8d0e190c14e0790203fbc8894dcf8
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451ab75da4bbafb03a38ade52d54a95904f9a6db6515a2731a4e9f0900429eb586be9ea5623e9629d1cc91edaff88ed5037677c76deb743552236b3ea21163fab46e635d6ed1606222844900c2cb47cb630845cf79b544996c48407e18383b20f4e134e3af23313480692cdfff61183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa8a80000a8a80000a8a80000a8a8000155555555555555540000000000000002a802a80280028002a802a802800280055555555545454540000000000000000aaaaaaaa00000000aaaaaaaa0000000155540001555400015554000155540002a802a802a802a802a802a802a802a8055555555545450500000000000000000
  | 0, 1 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a155555555515151515555555551515152828282828282828282828282828282800000000000000005555555555555555a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a155555555414141415555555541414142aaa80002a2a00002aaa80002a2a000055005000550050005500500055005000
  | 0, 2 => 0xaa00aa00aa00aa00aa00aa00aa00ab515151515151515151515151515151500002aaa80002aaa80002aaa80002aaa81010505010105050101050501010505a8a8a0a0a8a8a0a0888800008888000000000001555555540000000155555556a2a28282a2a2828000000000000000055555050545450505555505054545050
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000111111111111111111111111111111112aaaaaaa80000000000000000000000055555555545450505555555554545050aaaaaaaa88888888000000000000000141414141414141400000000000000002aaaaaaaa8282828000000000000000044444444444444440000000000000000
  | 0, 4 => 0xa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa00000001111111100000000111111112aaaa828282828282aaaa8282828282855555555444444445555555544444444aaaa0000aaaa0000aaaa00000000000111100001111000011110000111100000888888888888888888888888888888880000000050505050000000005050505
  | 0, 5 => 0xaaaaaa00aaaaaa00aa00aa00aa00aa00000000004444444400000000444444442828282828282828282828282828282d4545454545454540000000000000000aaaaaaaa00000000aaaa00000000000155555555555555555554000155540002aaa80002aaa8000000000000000000044445555444455554444555544445555
  | 0, 6 => 0xaa88aa8888888888aa88aa8888888889555555554141414155555554000000000000000282828280000000028282828555544444444444455554444444444448888888888888888aaaaaaaaaaaaaaab55540001111000015554000111100002a802a802a802a802a802a800000000055555555444444445555555500000000
  | 0, 7 => 0xaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a155555401555554015555540155555402a8000002a8000002a8000002a800000555555554444000055555555444400000a0a0a0a0a0a0a0a000000000000000044444444444444440000000000000002aaaaaaaaaaaaaaaaa802a802a802a8055005500550055000000000000000000
  | 0, 8 => 0xaaaa0000aaaa0000aa000000aa00000155555554000000015401540000000002aaaaaaaaaaa80002aaaaaaaaaaa800055550000000000005555000000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa0154015400000000015401540000000002aaaaaaaaaaa80002aaa80002aaa800011110000111100001111000011110000
  | 0, 9 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a155555555555400000000000000000002aaaaaaaa2222222222222222222222201010101010101010101010101010101aa00aa00aa00aa00aa000000aa00000155555555540154015401540154015402a2a2a2a2a2a2a2a282828282828282855505550505050505550555050505050
  | 0, 10 => 0xaaaaaaaaaaaaaaaa888888888888888955551111555511115555111155551112aa82aa82aa82aa82aa82aa82aa82aa855445544554455445544554455445544
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6242864062038640608284406080804
  | 5, 0, 0 => 0x60809930a0c4811a194182165c32830414b06506045950ca0c10128194503040422830404986504045920ca0c1010c454190040432831e0438651c0c1050ca0c1011a11460304045a8a06240865
  | 5, 0, 1 => 0x7018202194182105832830404d9a5
  | 6, 0, 0 => 0x80961a48330006086a22e198027180c1013cc001011a493066000d28202783300480808d24198003460469e0cc001811a88a866000c10116343300180c1011a858003040508634c001011a483186000c1013c803300060808d0c6d800a06080960cc00f820234f1d6
  | 6, 0, 1 => 0xc13202343300060988d3c198030060808d0cc006030434f176000c12f1a7833000608f170c69800304046ae0cc001013cb49066000c1011a19630004ac08d3c19800e060808d0cc006030234f156000c09e2a18d30006a808d3ca5800a06080a10cc0018202354066
  | 6, 0, 2 => 0x869e2e48330006080ad0c6180011a78a920cc00182027833b6000c1011a19d300180c1011a79800304e469e70c001826e04686600281823c5c3300060828d3c198036060809e0cc001013c49a866000da0202343300140c09e2a198033060808d0cc001011a849066
  | 6, 0, 3 => 0xc10142b43300480c08d2a198003040438d0cc0050304051066000c08d2a18c300180c1013c6980020234f120cc001be7a34f06600385030404330066301820235800c060808d44c00182028831a600f018202343300480c1015a198003042069e0cc005030404f066
  | 6, 0, 4 => 0x901820234330006046a12a19800c040469e24c001013c4831a6000c1013c18cb000604f2d2a19800304586970cc0060a060809e6000808d44483300480c10d2e198003820469e0cc001812c34a866000c1011b00330006080bf3c19800a060829e0cc001821a5c3186
  | 6, 0, 5 => 0x9c18202783300189018202358003052009e0cc01203040431a600301820234c3000608086346180031a78b950cc001818e34f0660000182022c3280140809e24198002031869e0cc001821a84b86601162011a783300063c1012c19800304796970cc021828434f066
  | 6, 0, 6 => 0xc060809e5ac0c1011a7834e7000c10d3c5c330014901820219800302354150cc0018202366866000c1011b303300060a58d3c1980030234f150cc0050304043186003018202586b00060a50d3c198003040648d0cc0018202896866
  | 7, 0, 0 => 0x60808d3c19c383540808d3c19c1be040469e0ce005030404f06600301820234f300060809e0c69818f040469e0ce0c1012c34f067060808d3c5433a4060808d3c19cf83040469e0ce0018202351066060808d3c5c3383054008d3c19c182033c69e0ce001820234f066
  | 7, 0, 1 => 0xc1013cb4330c060808d3c19c0030404b0d0cc0c1011a7831d7009018202343303040610d3c19c18202f469e0ce00182023431860609c811a783383040469e0ca5e183040469e0ce281820234f067060a2011a783383a40808d3c19c0020234f120cc0c1510234f067
  | 7, 0, 2 => 0x30434f170cc001811a78a8668a0c1011a783380060808d42198182023699e0ce0c1011a789067
  | 8, 0, 0 => 0x1820234f066
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc000fdcfffff000000000000000ff0f03039fe0000000000000fffff000fc000ff000ffce3e0000ff0fe3001f800000000
  | 0, 1 => 0xfc1f8fff0cfff039feffffffdf001f8f0f0cf1b00000ffffffff001f8fcf0cfdf001f8ffffff1b00000ff000fdce000000f00fe3
  | 0, 2 => 0x1c1ffff00f01c039fefcfcefdf03fff00fff003ffe07030f3020001f8cc000cd4fffff00000fff001f800000000001f8fff0cfdf
  | 0, 3 => 0xffffffffff000039c6ccccacd60000000000000001f8ffffffdf039c600000000001f800000000001f800000000039c600000000
  | 0, 4 => 0x1f8ffffffff039c600000cd6001f8fff0cf1b039c6fffffcd6fc000ff00000000000cc000cd4fc63933335329ffe07000000e4
  | 0, 5 => 0xffe0000ff0fe3fc63900000329ffe070f0f30e4039fe0000000000000ff000000fffffff000ffcfc0000000000003fffccfffcd7
  | 0, 6 => 0x39c6ccffacd6001f8fffff000001f800000f1b039c6ffccacd6039c6ffffffff00000ff000cd4e3e0000ff0000039c6fffff000
  | 0, 7 => 0x1f8f0f0cf1bffe00ffff0fffe000000000fe000000fffffcd4ffe0700000000fc63900000000fffff00ff0fe3e3e0000000000
  | 0, 8 => 0xfc00000000fe00000000ff0000fc000fffffffc00000ff000000e3e00ffffffe30000000ff0000fc000ff000ffcfc00033000328
  | 0, 9 => 0xffffff0f0cf1bfc00000000000039c6ccccacd6fc60103031020e3e0000000fe0e3e0000ff0fe3039fef0f0cf1b001f8f0ffcf1b
  | 0, 10 => 0xfffffccccacd6ff9c6ffccaffee3ff8f0ffcffbe3fc6ccffaff7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d092fc540fdcfffffaaaafa9fc2e4855ff0f63fffffaaaafa9f92525fffff560fd092ff550ffce3e4855ff0fe3fffffaaaafa9f
  | 0, 1 => 0xfdbfafff5cffffffffffffffff48bf8f0f0cf1b00000555505606dbfafcf4cfdfdaffdffffff7bfd092ff550ffce1a4855f50fe3
  | 0, 2 => 0x1c1b7aa00f01c6fbfefcfcefdf02f6d00aaf00392405030b30206dbfaece4cedf6dada00000a9f6dbfaa8a0ca9ffdbfafff5cfff
  | 0, 3 => 0xfffffffffffff279c6ccccacd692525aaaaf000fffffffffffffb7de7aaaaf89648bf8a0a0ca1bdaffdaaaafa1b279c68888a896
  | 0, 4 => 0x48bf8f5f5cf7b258c200000896d8bf8fff5cf7bb7de7fffffdf6fd092ff550ffc25082cc440cd4d8639333353292500200000084
  | 0, 5 => 0xffedaffff0fff4821800000209b74070f0f30e46fbfea8a8ea9f92525fffff560ffffffffffffffd092aa000a9c27fefcceefcd7
  | 0, 6 => 0xa7dc6ddffadf6daffdffffff7b48ad800000a1bb79c6ffddadf6279c6ddddadf6b5082ff550df4e3e4855ff0fe3b7de7fffffdf6
  | 0, 7 => 0xdaffdfafaff1bffedaffff0fffe100055550fe0b75a7fffffdf4b74070a0a3084d863922225209fffffffffffffe3e4800aa0a83
  | 0, 8 => 0xfd092ff550ffc92525fffff560ff5b7fffffffc90000ff550560f3f6dffffffe38240055ff0560ff5b7fffffffcd801033110328
  | 0, 9 => 0xffffffafaff9fff5b7aaaafa9cb7de7eeeefcd69040103031020e3e4855ff0fe3f3f6dffffffe36fbfef8f8ef9fcaff8f5ffcf7b
  | 0, 10 => 0xfffffeeeefedfff9d6ffddaffeebff8f5ffcffbe7fceddffaff7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 84 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 84 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 84 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 84 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 43
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd24bfe9b
  | 6, 0 => 0xea489a9fe6641d04e399ed5fe0379701dc71c598d3864eabd37497c9cf097fc5cbfa0de6cb6de26dc9dcc0d1c44f0aa1b75da4bbb2630033a44baa91a2731a4e97485f95943d8ee88eac80a88d5c9d228d33426f8329b9df7cc3d5997bdbd96d78a8109f7829dace74da41bc6c59f8686806fd8b59c88df7556cd20e51a432014d2160bd4b8d866247cb63084541cdfd427ffe9d3134806928dd5a3c2029ed421f376cbd1c041e2e14e06d24
  | 7, 0 => 0xffa47019ce630649be7047f68a8e20287d93125060b05f565f4485972faee1db2ebb9d3527880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xd2e2cd04
  | 6, 1 => 0x54b
  | 7, 0 => 0x6c2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 110 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 110 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 38 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 38 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 78), (15, 79), (18, 82), (19, 83), (20, 84), (21, 53), (21, 85), (22, 86), (23, 55), (23, 87), (24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 53), (52, 60), (52, 116), (54, 55), (54, 62), (54, 118), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 104), (73, 77), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 82), (80, 84), (80, 112), (81, 83), (81, 85), (81, 113), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
def r1sG : List Nat := [12, 13, 14, 15, 18, 19, 20, 21, 21, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 37, 37, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 52, 52, 52, 54, 54, 54, 64, 65, 66, 66, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 80, 81, 81, 81, 88, 88, 88, 89, 89, 89]
def r2sG : List Nat := [76, 77, 78, 79, 82, 83, 84, 53, 85, 86, 55, 87, 56, 57, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 98, 99, 100, 53, 101, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 53, 57, 113, 58, 114, 55, 59, 115, 53, 60, 116, 55, 62, 118, 96, 97, 82, 98, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 76, 104, 77, 105, 78, 90, 106, 79, 91, 107, 82, 84, 112, 83, 85, 113, 90, 92, 120, 91, 93, 121]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [82769173887052, 78267714517088, 98162741234772, 45462752546400, 59572393037112, 51811454181432, 78199328890957, 97981948187212, 54258845766240, 59503673172280, 78199261782099, 98051006026296, 54053359995960, 56209735180341, 81544774235488, 78199127367764, 98059662024760, 77095522361676, 98050332316256, 97990537990740, 82648514050144, 51811387072565, 49603774927416, 73886847481952, 78268048367692, 54001820000312]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 5
  | 6 => 218
  | 7 => 879
  | 8 => 425
  | 9 => 29
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbb49d6797b4d23b9414066bc09c8c9df0143b3fc
  | 6, 0 => 0x4990f609491731a9480cd5504755361344f9de3544a55d8b44a103824418f5f2432de64f4324c1464233358741e7783440f402933f45516a3df2c24f3ce1042c3bdfca73399b8acb391b07d7384c91563701c371350d72e8319eea1e2f1a50722db325ee2cebedb02c8da7d5293824c2242868b7239b21872381e190203491362033376c1e2fb0351e068f561dc6c33b1bfd15d61a5ba74f19e259cb19dbbd3517d1e8d616c44f9915b9206e141d425d13cce6dc12e2fc36115aaef61136291810d4a6621063c2940f8c32a00e85ff850dd5866d0cd928c50b5717dc086b82c2072a1e05059900ce0549c76d04e9cd90025c5f7301c6b552011bc3fa002a2ee0
  | 6, 1 => 0x9bafdf489b3025b499dfe77a98d98c799814109095ea2d1b951bf7d593e8a667928e005d9247c06190842cdb8fb1082f8fa189da8cf978fa8cdb9e198c7663b88af057a98a0ff7cc8915c10d890e09fe85331189849db64282b7e61a81ac4cb681452aba7e59e26a7a9ffaff79983d8b789e5b3977d76b2e77c37af073dafe607198337a7009635a6f1703326dbbdc7068fe8341686ad0dc67c565766656fdac65ec624b63ab322c632b2790628df3f8625508b66244c95c603143f66030bd855fe8520a5fcc97555f5691235e6753d3599829f2594311d456ac797453f83c585355aeda53155e8352109a1b51e23dae505ff607505971664b15ac6d4a219f00
  | 6, 2 => 0xdeb2323bde81c452dc2d213adb638817d96000e0d8b38266d5e8cc24d482d852d1dae6fcd12d4ba0cff27c6acfaa7cc5cec4ab29cec286a2ce036593ccbf85e1cbdd53ddcb5a651cc8ec9721c72d6b45c6db0491c6d8f083c59decfdc3744c4fc2d7946fc1f91b77c1a8ff76c15ea5d0c154a344c11ed75ac0442bcdbeaecd48bbcc9c4ebaba114aba78e074ba24c603b9ca7f72b7c02db0b70fdd23b667e2cfb65ab9e9b631306ab3c1e39ab2f60f15b0acc47aaf39238aadd9abaaadb525ccac2c636eaa66b0beaa548321a9752ec2a80385fba7c21836a74b81dea5caf22ea4264078a2c654b6a1905331a0951ecfa00ebe809edb5c279da98f5d9d826488
  | 6, 3 => 0xff3698dffb2a693efb046958f8c0646bf8bd32dcf67313e6f62aedd8f5d78a13f490ecd5f4905962f2a95afff284d521f01ee659ef243276eee72fcfed473d71ecee3caaeaa1b000ea6493c6e6e45b08e512b5dae4c531f4e3ab0b7ce1200036e0541311df4548b4
  | 7, 0 => 0x1181a7f2116be7331160b519110fb50c10d0e74110c2f50510820ec210048b0e0fc21ad20f4dab8f0f00e9b30f00e8f20ebc0eab0e6fa2b50e3a65150e150fb00d4fd2870d3eed5c0d22bdcc0ca2e5a90c7ee93d0bc6899d0b37ca880aef37990ad222a80a8f14d40a8a9ccb0a56a2dd0a3f68350a3854170a16031a0a0916cb09e815d909928d3a0929abb7089a90f10842130f083bae3407b3f6a506e6a5af06da9beb068c8fb70665b10d05cd0c7905b0d54a0596697c05856809057fc98505674f4a05566afd04cf7e7604c274a2049e40940453a71603747a5c03037fac02bd11b1029be8b601701e9d01574ffd012c01f600bd337000957acb00086ca6
  | 7, 1 => 0x253ce80a252081eb24974fb82481a9c52457c9732449b05c23daaaca23c86183231151c22304fb0d22fa8dcb22c9928a221de1df21aef5ac214d3cad212f8dbd212b7e1e203bddc5200418631fdd55ed1f83d1e61f72cf5a1e6a217b1e21ba521e0eed781df8bd821df416091dc56f2a1d04ddf91cfaceec1cf746f51c71e4881c49a2971bf5e1041a8af6b41a3cd7d119fe0bd519e1f3a119c4bac9194dd8bf191619d018784c76185335d21815c0da17f3691517ac9467175e0d3117496375173fb097163d2d17163115271626d59d162398e115e1007b14e9bf2213cca60e1385109f134c178f12b0971f129659da1295148f1280c4e812456c1d118b2697
  | 7, 2 => 0x3bc32dcc3bac22e33af7f12a3a6cd1d939f0b0df39c4b5a939919f96392f9790371bbcba3704460636c2c6103674f5543660c11a3647313236289c4536156009357ed6e1352a87163403f10633d4889233754981334864763315346132c06a0632bdc41632988ce5328181fc327dfa0532788886318250eb315b24cc3032fbe92fa1bc442f60af922f54374e2f4f3ae72ee83a8a2e5488252e51e2ac2dfeff862de1a7bd2d926b132d0d35552d054bb12cc663a72b895bc02b2437f12ae907422a79db8b29e34875296d4243293bf0c228f0bc2c28ccdb7c28b5ac20289969d02877ab4127a47321279c0d672731824d27085b02265d765725b64e9e2540486c
  | 7, 3 => 0x4fc6afea4f40803b4e53b6504e13becf4e04f6154d974eeb4d4045134cfe34a34c83a5fa4c7868a14c37c6724c0a31dc4b5bdbda4b4d97c54b1ddb444afd6da54afb74aa49dd75b7498de1cf48471d164800f8fb4767001747554273472ee203472c79c246cafe8146b64bf346115abb45d1dfad45a8854c45931c3c45553f8845021bed44c5664a449aec0f447d26644458a086443311184412fe8644119b1b42eea78f42a79a2e42960b87428bfec1427d6d00426d23c9426a40324234e402421a610e41ee1c4e41a3835240f7fddb406732c94062e765405f465d3ecf1afe3e43a00d3df1af803dc122773d87793c3cabcc2d3c766e513bcbb1963bc6ce88
  | 7, 4 => 0x64ac2bc86454d96c6403b65763f6989a63963ac56348162062f03d9962e40f5e629ec877627501436119dcfd60d4b51860c2b5c860b4e2815fc99ec35f57bf115f4173ee5ecd89fe5ec343c25d296aa35c7bbd575c69f2f15c34b5515bce6d9b5b2f385c5b0364165aa0a9f95a9addfb5a9269665a8818315a7d058d5a7aa17659b96e7759193b285843081a57b3b768577b60b0572a3662570ec13856ef3fcb56bd98f5566de42456522feb563011c7561afe2755e5f96d55ae46e1556ef3b354d16d1a54adaf9554ab2a7e53fe502253b74a9a533f520a53197ccd530a146a522f72ed51faa842518a81b55171bdfd5149e0dc510e3f3a50da0ef24ffccd40
  | 7, 5 => 0x74a825d47487145073dba24373ad028b737288607318b35072e9199272b157127283d817727bfa01720702d171f0a60171d4fb0671bb6861713c407e710571fe70ec57cc70a9f0aa7062918c70607915705a60a270037b9a6ee9cbbf6ee57a966ed9ebf36e93a4626e6c0d696e3cf1986dd6adb06dd475796cf638bd6cf2899a6cc13a4b6c7422766c1996f76c0131a26b7f01cc6b34f9f16b12ba756acca3e36a0ff7c169b666e96951591a6931d89668f20d4768825ff86881d3436849dfc267f8662167f50e0767a33ad967501ccf6747949566b904216686066f6646134d65f834e66566451d655cc679654a16256546d6d46526cf0a64f7605e64c51370
  | 7, 6 => 0x875cc5a7875bae168739ef878645f255861c2e0f85c8c271848f9194847892e484028cb2834dc40283226fb383134f6282c4879382a38e598266625e82649a20822613d1821ad68b81ced8ce817ed132816731008122caca806297bd804ce90d7fad0ce27f570ff07ebd748f7eb5b3787e9994d17e6a77537e476e5d7e44617c7e0913087d58310d7d2177ed7d0d2faf7d0c44407cea88a37bf2df207be6b32d7bbd82d77b34023b7b0c71ee7ac74f847a5ea1907a2dbd7279bc33b479a82483796f777579166a9a78b5d8b378a437e778892d3978804a33786ac26e77c37af07767927f76edce1f76c8b65875ad6749755b6da47555acf5752bd28974d11cd3
  | 7, 7 => 0x9a3e723999f4be9d99cc5afb9969f8b998dce2479886f9ef983f724e981a16b397558bde96ffd3bf96ec295d96eaa7f896d51fb796cda99a96c8486896c5f82596aa27e19667385796416d52957ad503953cfee293fa080b93ed1cdc93cbe0d2937bc7e492cbdb9a929e47d191d10b01917a4b4e9162ab0990faa97290f1b5b190b53a4990864efd9064906e90243caa901b65d28fd751e68f156fc48ef38f198ec54b3f8e8f31768e51afca8da333cb8d30e9e78d2d2d998cee458f8cc4bbda8c3df0498c0fcc978be6761c8b9379568b25766d8ab285998a3541e5892ffc6e88de689b88c14bb888856b3a884a06e7880948ff8802ad1187ef607b87e2d2c0
  | 7, 8 => 0xaadd1ef4aa9420a4a9f31830a9e134e3a9be5ca7a99ad198a994c2c5a92d13a9a8c8c70fa89b58dba8069e47a6b750cba696b787a664adcfa641fffca5f12649a5eb437ea5ae07a4a5297a3fa4ed4832a4dddfcfa49337c9a47c2b62a430f6cca3f43a8ba3d9a470a37e9414a359989fa3597091a2fc614aa2b3e0a9a269bdb0a209c314a1d567b1a1c4a359a1bba7cca1b19ad6a08d7b9ca0801229a03607f4a024850da010f3e09fe3b1b99f8d96e79f6208409ef1b5419eecf1c19ed2da6d9e4b06549e4535ad9e2701e89e1e2fe69e176ecb9e0b91d79d39eba59d12b76f9cc20a7c9cbdc6f39c00885b9b8d484a9b7673659b7335b09abc16a09a552cae
  | 7, 9 => 0xbb34bab4bae4bf4cbabbfff4ba8d4357ba3e9c41ba2102eeb9944523b94cd0e8b9375b9fb8d0c4b4b8c6f41fb8c5fb2db8a17599b86da8c8b83e8df4b7ca69b3b7c02db0b6fad843b6ec5d83b6d3c395b6a0808bb5e76f9bb5d52153b5c516d5b5c0e8cdb530286ab50a61c8b4b86120b45b3c1bb426320ab41304f0b4098ec8b3dd09e5b32f464fb30ac071b2d23b4ab1ea7882b13fee63b08b6749b02ebbaeb0040d53aff5525cafbc9d27afb28417afaa1dc6af9c5338af750a15af2f93d3af1bc730aeb1f0d4ae34a141ae165f8daddfb1cdadd6e78dadc1bc9cadbefb81adbe34a5ad76d7fdacc4bd5cac65e7a8ac5bd2c7ac2d1129ac1fcc24ab192b4b
  | 7, 10 => 0xce2a00c4ce135fd6cda85886cd2dcdf1cd1e1aa5ccb1f89dccb0237dcc731093cc41be99cb81e411cb761153cb735301cad384d9cad1201bc97b1a82c945605bc906c22ac8c84686c8c49cb4c84616bcc825cba5c7bdcecdc7b683f0c6e0e609c6b028efc56fb8e0c55a2346c537b917c53154c8c5186684c4a44610c4a27a40c4a0b950c465a25dc45d49c2c42598aac3eaac78c38757b6c3171db2c2c02331c2a73ab7c244f79fc1dcdf04c1af5cdcc1609695c0c99b53c042572fbfdc2143bf83f7c1bf57f4fcbeb67797bea16afebe8be309be5ac951bdcc3961bd858808bd339cbebcf52ed7bc5c52a1bc21c0afbbd46856bbc40b66bbb0548ebba7e2a8
  | 7, 11 => 0xde50faa1dde397fcddbba01fdd8012f5dd777b33dd5f9754dd455094dd3d3700dd0fc000dcae06e2dc9f5b07dc9b34e1dc36dbffdbbbd8b2db2135bed9c90dbbd9c529f5d9b69e25d9b4fd8bd969bdaed95125ffd90dbaecd8c552dad8726130d82b1f97d8034276d756daf4d72631afd70bc4e8d6e35804d66f72fcd600ba5dd5fe0f03d5e8cc24d5bd402dd566688fd52c3a82d4f3ebffd4d97a80d486754ad43ee6d4d3e51f19d3e17c61d3dcf19fd3d6489fd39c51fed34c6c91d346fc7bd31518c0d275bea4d240b5b8d1fcdceed16d7dc2d140a754d126340dd1012d1bd0298d22cf8fac33cf6442f3cf38cdaacf007eb0cefcf6b9ced644e2ce4da72f
  | 7, 12 => 0xf1ee5b8bf0ae30e5f0062b26efeb3a30efcfb7edef189e53ee573222edc8dd90edc161b4edb1d2a7ed970bf3ed4a3ecaed30e0a1ecfba301ecdf4bdaec975f9aec1a5c24eb870020eb477ce2eb278531ead19e9beab89a10ea5ac554e9f30323e984d8d0e8f75c4ae84f7ceae83190e8e82947f4e8174263e7f61a17e7d97a98e7ab29c5e7911db5e7838ffee74ea068e6753491e668c321e603d098e5dd8716e5d3c32de5cbe1cbe5abbc3ae4e67999e4721336e407cce0e3e5fccbe3e02e5be31ab5a9e26e299fe238abade21090ece1e899f6e1e5b27fe1c871a9e1a6b31ae13de105e1366727e0e9f8b1e08e32fbe062fcdbdfc005fcdf358e02dee55677
  | 7, 13 => 0xffb18372ff3a73d5ff237150ff1b1ef2fd9c6aa0fd29e40ffc792c06fc67ec09fc5978d2fbf733d2fbf145f8fbda0209fbc6e395fb6e9cfdfa6d2ca9fa0eb0fff9573119f9494da8f93ef24ef89ec72ff874c9fbf7ae3510f7481018f6fc0241f6f02a50f656ca3ff5fa0bddf53d71f8f4dc82a0f4d3bca8f4b1a107f447d024f3ff4328f3e65ab9f3aafd0ef3a93316f3a53ff6f3412ecff2f3bd82f2f19ae5f2af6122f2967310f273dbfef264f621f2536c16f2366f09f21768ec
  | 8, 0 => 0x2d5db3a82cfa0dc62c54b4db2c05ae5b2b61d0852a23fcd82a134ad9299e18fb26e769e826c7b7642603f20d24582c84242898c823d0a85322722fb322643afd20e98c7920d53b2f20d44a151f62a8161f1de2f31d6b14241d29cf891ca7503e1b5611741aa6076c1a8bf4d21a69146e19cec221191da05117beeb92179e925317583170168f19c11634e8be15ecdf7b155b231b14f6021314eae91714e4c638143b447a13e03d4013d5d67113b0aa691312c72d12621fea11afeca810cf47f7105fae6e100ddd370f59536d0e6e27760c3965cf0b15f2c70b060931090539cd07a8ecb80703f3cf04e2615e039fa6b501701e9d01203cb5007ff02200274461
  | 8, 1 => 0x546fb41b53f686ff52ffcd5b52f4ce40529792314fd860234ef8d9b44c976bcf4ba7eb934b7de2204a80849f48c49ed048812873485d335648262bfc479b573f4750e8494747e7a846a7880d45d30e8d454ab35b451c491b451b37f944832c8744542e9c431145a441bedf3841579f7d4129e34b411db98440c24e1740bb73744004bb263fa2db913f6bf1183f5b16513f3c68383ee651823ea9d6383e70b6583d5acb853d08017939fd135939d18c6139575b63394fb8b438bf936638b598033878e26b379bce513758d8c136703f89360b263134f2412834ee810e3380ffa7333debc0332bc412326090e23162337830f8a7682fb4642a2e33970b2de25075
  | 8, 2 => 0x7432ac4a73d6544573c806ee734612e3733d97b772b08f1671e3484c712eded3712464306ffb47d66f7703606ece9a516dc9ac696d7021b16ca5b7746c7230226be59fe46bc50eb06ba28d866b6945db6a971b2969f47773698745fb694327da6810f87c66a00faf668c0c926633c4bb65a3f96a65a07173648b31c763e72fb7635573576341849a6256236e61f6fab761da8d7c619d587e6176ff9361437d3a612176f45ffebdc45fe8db155ed814615e46c38d5e2929975e10b92b5d220a4f5cd9d4965c5e68305c13339a5bbbe13e5b104e755b03cc9f5ad63cb15abc8ed05a2ad2705a10bfd659e3bf5458afec9556dcfc7456bc14ea5627727b5624840a
  | 8, 3 => 0x9d5b548d9cf57c319c702a6a9c5450049af4a6149ac5a49b9a24df759a1ae87b99563c299953801d98dd79eb973ed5bb971b78fa96c7ac3d96207c389609484e95a94f0e9579d74f93ef512a90f3b9b09016997d8fd5b8278f7b7f1a8e51afca8d9f7cfb8cf5db518ca426748ca08ee28bd5dd3d8a80765f8a4cadd08a31c0758a2e6d01890870db873abcfc873a781286dc950e8494356b84800e6c846c584a84554d618379858d8335bccb814eb2438028538a7f4e6f717edfe1557e29734e7dbe67387b71e4607b6994847b4f81ea7adff66a7a8977857a4f0517796de2c778dc266778684b4e781bbe8877666fac7761408c7656ba3b7610422375ae762f
  | 8, 4 => 0xc24a4dcbc2054b3fc1d0a481c1c7c6d9c1905420c1162fb5c01f313fc010bcfdbe91cc00be9151c1be47eddbbdd4fd07bd29a123bcfc50b1bceb6dddbca76cc7bbe3c326bb25247fba7e2584ba6412eab8fca74cb8a6039ab7f3667ab7687b7fb7304f88b6e81122b6ad522db3a73663b38bd90ab3294770b31cb028b2eae545b270e6dfb1c7f7b8b1b9b89cb1b07a29b1835a13b12b8a76b0ba412eaf3dcd76ac4113c9aba938e9aba72f48aa8f5ebaa9167427a90a9eb1a8fc6209a7451c10a6132c8fa5131d6fa4dddfcfa44f8f04a2dc573ea2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9ee876949e7fde839e57715f9d7dd3be9d74f308
  | 8, 5 => 0xe6b6c017e60659a2e548998ee5439b84e4fa4eb6e4ee52bee3db6be9e231d891e1e9a166dfdddd12dfae7212df7e4a35df333469deea97d0ded08536dde64920dd2e048adb9cc1d4da67937ed9d02d79d92f797bd90dbaecd8bf007fd86244efd7575791d64c5e49d5d65817d4f48d21d4289873d303e22ad2ef3c3dd2e7ae7fd170931fd134612bd1300d07d0a58c92cf7e006acdfdc547cb9127c3cb56f0a8cb510693cb4a5d35cb10881bcaa8a944ca78034cca247a61c9a9074bc963e4c0c95ae30ec954b4f9c949d226c93813c2c8aa0be9c8056c20c78ef939c74fc98cc749d4ecc6160ec4c50d2899c4c3a943c4852277c404d970c3a8c66bc25b793e
  | 8, 6 => 0xff958801ff8781e4feb4916afe9888c1fe1aa226fdf39789fd833675fd6648a9fc53be82fc519ce6fc1715cdfbfa4a8afbb7c077fba678c4fb688e2afaea3f8cfa4cc15df9eda84ff8213c27f7c4f1aef7705476f5fca222f5d284e5f589f083f4ae1d67f43ab31cf2d80fa1f2a17b2cf2301733ef56e089eee682d4ee9ef714ee573222ee43f5cfee18f3a5ed6113afea5ac554e81538b7e7a23e5ee7629ee4e6c9add1
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9c2f82f95b777c4cfb34acaf8ac905a35abfe9dd5aa83b7fa904481bd7be7163e6c79d2d16992b6f74d8b8bdc475dbbe836c21e2330be63352a92cbe4227957f71b37b02519d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000fffffffffcfcfcfc0000000000000000ffff0000fcfc0000ffff0000ecec0000ffffffff00000000ffffffff00000000ffff0000fcfc0000ffff0000fcfc0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffffffff0000000000000000
  | 0, 1 => 0xccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcfcfcfccccccccca8a8a8a8888888880000000000000000fffffffffffffffffcfcfcfcfcfcfcfcececececececececf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 0, 2 => 0xffaaffaaffaaffaaffaaffaaffaaffaafcfcfcfcfcfcfcfcfca8fca8fca8fca8ffff0000ffff0000ffaa0000000000000000ffff0000ffff0000ffff0000ffffffffffffccccccccffffffffcccccccc00000000ffffffff00000000ffffffffffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000
  | 0, 3 => 0xffff000000000000ffff000000000000ffffffffffff0000aaaaaaaaaaaa0000a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0ffaa0000ffaa0000ffaa0000ffaa0000ffffff00ffffff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00fffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfca0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
  | 0, 4 => 0xffff0000fcfc0000ffff0000cccc0000ccccffffccccffffccccffffccccfffffcfc0000fcfc0000fcfc0000fcfc0000fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffff00000000ffaaffaa00000000ffaaffaa00000000ffaaffaa00000000ffffffffff00ff00ff00ff00ff00ff00
  | 0, 5 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffcfc0000ffffffff00000000fffffffffcfc0000fffffffffcfc0000ffff0000ffff0000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f0000f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fffff0000ffff0000ffaa0000ffaa0000ffff0000cccc0000aaaa000088880000
  | 0, 6 => 0xffffffffffffffffaaaaaaaaaaaaaaaa00000000333333335555555577777777ffffffff00000000ffffaaaa00000000fcfc0000fcfc0000ffff0000ffff0000ffffffffcccccccceeeeeeeeccccccccff00ff00ff00ff00ff00aa00ff00aa00ffff0000ffff0000aaaa0000aaaa0000ffffffffccccccccaaaaaaaa88888888
  | 0, 7 => 0xf0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0ccccccccccccccccddddddddddddddddff00ff00f000f000ff00ff00f000f000fffffffff0f0f0f0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc0000000000000000ffffffffffffffffffaa0000ffaa0000ffff0000ffff00000000000000000000ffff0000ffff00000000ffff0000ffff
  | 0, 8 => 0x3030303030303030303030303030303fffffffffcfcfcfcfffffffffcfcfcfcffff0000ffff0000ffff0000aaaa0000ffffffff00000000aaaaaaaa000000000000ffff0000ffff0055ffff0055fffff0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffcccccccc0000000000000000f0a0f0a0f0f0f0f0f0a0f0a0f0f0f0f0
  | 0, 9 => 0xffff0000cccc0000ffff0000cccc000000000000ffffffffffffffff00000000ff00fc00ff00fc00ff00fc00ff00fc00ffffffffccccccccffaaffaacc88cc88ffaa0000ffff0000ffaa0000ffff0000ececececfcfcfcfcececececfcfcfcfcffffffffffffffffffaaffaa00000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 0, 10 => 0xafafafaf8c8c8c8cafafafaf8c8c8c8cccccccccccccccccaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00aa00aa00fcfc0000fcfc0000a8a80000a8a80000fcfc0000fcfc0000ecec0000ecec0000ffffffffffffffffffffffff00000000ff00f000ff00f000ff00f000ff00f000ffffffffffff0000ffffffff00000000
  | 0, 11 => 0x3030303ffffffffffffffffffffffffffff0000ffff0000ffff0000ffffffff00000000ffff0000000000000000ffffffff00000000ffffffff0000ffffffffffffffffffff0000ffff0000ff00ff00fc00fc00ff00ff00fc00fc00ffffffffccccccccf0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f00000000000000000
  | 0, 12 => 0xffffffffccccccccffeeffeeccccccccf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffff00ff00ff00ff00ff000000ff000000fffffffffcfcfcfcffffffff00000000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ccccccccccccccccffffffffffffffff
  | 0, 13 => 0x303030303030303131313131313131300000000333333330000000033333333ffffccccccccccccffffccccccccccccff00f000ff00f000ff00a000ff00a000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0fffffffffefefefeaaaaaaaaaaaaaaaaffffffffccccccccccccccccccccccccffff0000fcfc0000ffff000000000000
  | 0, 14 => 0xffffffffffff0000ffffffffffff0000ffffaaaacccc8888aaaaaaaa88888888a8a8a8a8fcfcfcfca8a8a8a8fcfcfcfc0000ffff0303ffff0000ffff0303fffffffff0f0fcfcf0f0fffff0f0fcfcf0f0f0f00000f0f00000f0f00000f0f00000fcfca8a8fcfca8a8a8a8a8a8a8a8a8a8fffffffffcfcfcfcaaaaaaaaa8a8a8a8
  | 0, 15 => 0xf0f0f0a0f0f0f0a0f0a0f0a0f0a0f0a0ffffccccccccccccaaaa888888888888a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f003030303030303035757575757575757f0f0f0f0f0f0f0f0f0f00000f0f0000000000000ffffffff00550055fffffffffcfcccccfcfccccca8a88888a8a88888
  | 1, 0 => 0xfffff0f0fcfcf0f0f0f0f0f0f0f0f0f0ffffffff0000000000000000ffffffffffffffff00000000ffaa000000000000fffffffffcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffffffffff0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ff00ff00f000f000ff00ff00a000a000
  | 1, 1 => 0x55005500550055fcfcccccfcfcccccfcfcccccfcfcccccfffffffffffffffff0f0f0f0f0f0f0f0aaaaffff00000000aaaaffff000000005f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0f0000ffff0000ffffffff0000ffff0000aaaaaaaaccccccccaaaaaaaaccccccccfffffffffcfcfcfcffffffffecececec
  | 1, 2 => 0xaaaaffffaaaaffffaaaaffffaaaafffffffffafafffffafaaaaaaaaaaaaaaaaa00000000000000005555555555555555aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbafafafafafafafafafafafafafafafafafaf0000afaf0000afaf0000afaf0000cfcfcfcfcccccccccfcfcfcfccccccccffffffffccccccccffffffffffffffff
  | 1, 3 => 0xfcfcccccfcfccccc0000000000000000ccccccccccccccccffffffffccccccccfffafffafffafffaaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafaffcfcfc00fcfcfc00fcfcfc00fcfcfc00ffffffff00000000ffffffff0000ffffffffffffffffffffffaaffaaffaaffaafffff0f0ccccc0c0fffff0f0ccccc0c0
  | 1, 4 => 0xffffffaaffffffaaaaaaaaaaaaaaaaaaffff0000cccc0000cccc0000cccc0000ccccffffccccffff00000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c00550055005500550055005500550055fffffffffcfcfcfcfcfcfcfcfcfcfcfcccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000
  | 1, 5 => 0xfff0fff0fff0fff0aaa0aaa0aaa0aaa0fcfcfcfcccccccccfcfcfcfccccccccccccc0000cccc0000ffff0000ffff0000fffffffffffffffffcfcfcfcfcfcfcfcffffffff03030303ffffffff03030303ffffffffffffffffffffffffaaaaaaaafffffffff0f0f0f00000000000000000aaaaaaaaffffffffaaaaaaaaffffffff
  | 1, 6 => 0xffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0ff000f000f000f000ff00ff00ff00ff00ffffffffccccffffffffffffccccfffffffff0f0fffff0f0fffff0f0fffff0f0ccccffffccccffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 1, 7 => 0xfcfcfcfccccccccc0000000000000000ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ff00ff55ff55ff55ff5500000000ffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffff0f00000000000000000ffffffffaaaaaaaaffaaffaaaaaaaaaaffffffffffff00000000000000000000
  | 1, 8 => 0xf0f00000f0f00000f0f00000f0f0ffffaaaaffffaaaaffaaaaaaffaaaaaa03030303030303033333333333333333ffaaffaaffffffffffaaffaaffffffffffffff00ffffff00ffffff00ffffff00fcfcfcfc00000000fcfcfcfc00000000ffffffff00000000ffffff0000000000ffffccccfcfcccccffffccccfcfccccc
  | 1, 9 => 0xffff0000ffff0000fff00000fff0000000000000333333330000000000000000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f00303ffff0303ffff0303ffff0303ffffafafaaaaafafaaaaafafaaaaafafaaaafcfcfcfcfcfcfcfcfcfc0000fcfc0000f0f0fffff0f0fffff0f0fffff0f0ffff
  | 1, 10 => 0xaaaaffffffffffffaaaaffffffffffff00000000ffffffff0000fffffffffffffffffffffafafafaaaaaaaaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcfcfcfcfcfcfcfcfcccccccccccccccccccccccccccccccccffffccccffffccccffffffffffaaffaaffaaffaaffaaffaa0f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 11 => 0xff00f000ff00f000ff00f000ff00f000005555000055555555555555555555ffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffff0000ffff3333ffff0000ffff3333ffffccccccccccccccccfcfcfcfcfcfcfcfcfafafafafafafafaaaaaaaaaaaaaaaaaffff0000cccc00000000000000000000
  | 1, 12 => 0x333300000000000033330000fffffffffcfcfcfcffffffffcccccccc00550055ffffffff00550055fffffffffca8fca8fca8fca8fca8fca8fca8fca8000000000f0f0f0f0f0f0f0f0f0f0f0fff000000ff00ff00ff000000ff00ff0000000000ffffffff00000000ffff0000ffaaffaacc88cc88ffaaffaacc88cc88
  | 1, 13 => 0xffff000000000000ffff00000000ffffffffffffffffff00ff00ff00ff00cccccfcfcccccfcfcccccfcfcccccfcffffffcfcccccccccfffffcfcccccccccffffffffccccccccffffccccccccccccffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fefefefefefefefeaaaaaaaaaaaaaaaa
  | 1, 14 => 0xff00ff00ff00ff00ff00ffffff0000aaaa0000aaaa0000aaaa0000ccccffffccccffffccccccccccccccccf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f50000000055555555555555555555555500000000ffffffff55555555ffffffff000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff
  | 1, 15 => 0xccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf00000000ffff0000ffff0000ffff0000ccccffffccccccccccccffffccccccccfffff0f0fffff0f0f0f0f0f0f0f0f0f0fcfc0000fcfc0000cccc0000cccc0000ffff0000ffff0000ffff0000f0f00000
  | 2, 0 => 0xffffcccccccccccc0000000000000000ffffffffffaaffaaaaaaaaaaaaaaaaaaffffffff0000ffff0000ffff0000ffffffffffaaffffffaaffffffaaffffffaafffc0000fffc0000fffc0000fffc00000303030303030303fffffffffffffffffff0fff0fff0fff0ffa0ffa0ffa0ffa0ffffffffffffccccffffffffffffcccc
  | 2, 1 => 0xfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffffaaffaaffaa0000ffaaffaaffaa0000afafafafaaaaaaaaafafafafaaaaaaaafcfcfcfcfcfcfcfcfc00fc00fc00fc00
  | 2, 2 => 0xffffffffccccccccffccffccccccccccfcfc0000fcfc0000000000000000000000000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaafffcfcfcfcfcfc0000fcfcfcfcfcfc00000f0f0f000f0f0f000f0f0f000f0f0f00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff
  | 2, 3 => 0xffaaffaaffaaffaaffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffffaaffffffaaffaaffaaffaaffaaafafafaf00000000afafafaf00000000fcfcfcfcfcfcfcfcffffffffffffffff00003333333333330000333333333333fffffcfcfcfcfcfcfffffcfcfcfcfcfcfffffffffffffffff0a0f0a0f0a0f0a0
  | 2, 4 => 0xffeeffeeccccccccffeeffeeccccccccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ff0fff0fff0fff0fff00ff00ff00ff00fcfcfcfcfcfcfcfcfcfcfcfc00000000fff0fff0ff00ff00fff0fff0ff00ff00ffffffffff00ff000000000000000000ccccccccfcfcfcfcccccccccfcfcfcfc
  | 2, 5 => 0xf0f00000f0f0f0f0f0f00000f0f0f0f0ffffffffccccccccfcfcfcfcccccccccffffffffffaaffaaffffffffffaaffaaaaafaaafaaafaaafaaafaaafaaafaaafffffffff00000000f0f0f0f000000000f0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffccccccccccffffffccccccccccf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0
  | 2, 6 => 0xffffffffffffffffaaaaffffaaaaffff0000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fffffffffff00ff00aaaaaaaaaa00aa00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ffffff00ff00ff00ffffff00ff00
  | 2, 7 => 0x33333333ffffffffffffffffaaaaffffaaaaffffaaaaaaaaaaaaaaaafff0fff0fff0fff0fff0fff0fff0fff000550000005500000055000000550000000000000000000055555555000000000055ffff0055ffff0055ffff0055fffffffffffff0f0f0f0aaaaaaaaa0a0a0a0fff0fff000000000fff0fff000000000
  | 2, 8 => 0xffffffff00000000fffff0f000000000ffffffffffffffffffffffffcccccccc00ff00ff00f000f000ff00ff00f000f000000000fcfcfcfc00000000fcfcfcfcfffffffff0f0f0f0ffffffffa0a0a0a0ffffff00ffffff000000000000000000ffff0000ffff0000ffff0000cccc0000aaaaaaaaffffaaaaaaaaaaaaffffaaaa
  | 2, 9 => 0xaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0fcfcfffffcfcfffffcfcfffffcfcffffffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a003030000030300000303000003030000aaaafafaaaaafafaaaaafafaaaaafafa0000ffff0000ffff5555ffff5555ffffaaaa0000ffff0000aaaa0000ffff0000
  | 2, 10 => 0xffffffffffffffffffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffaaffaaffaaffaa0000000000000000ffffff00cccccc00ffffff00cccccc00aaaaaaaafafafafaaaaaaaaafafafafaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0
  | 2, 11 => 0xffffffffffffff00ff00ff00ff00ff00fffffffffcfcccccfffffffffcfcccccff00ff00ff00ff00ff00ffffff00fffffffcfffcccccccccfffcfffcccccccccffffff00ffffff00ffaaff00ffaaff00fff0ff00fff0ff00fff0ff00fff0ff0003033333030333330303333303033333cccccccccccccccccfcfcfcfcfcfcfcf
  | 2, 12 => 0xffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaababababababababababababababababffaaffaaffaaffaaffaaffaa00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00ffffffffffffffffccccccccffff0000cccc0000005500550000000000550055000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 2, 13 => 0xfffafffafffafffaffaaffaaffaaffaafffff0f0fffff0f0ffffa0a0ffffa0a0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffffffff0055005500550055f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000000000005555000055550000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 2, 14 => 0xffffffffff00ff00ffaaffaaff00ff000000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffff00ff000000ff00ff00ff000000ff00000000ff000000ff00ff00ff00ff00fffffffffffffffffffafafafafafafafaffffff00ffffff00aaaaaa00aaaaaa00
  | 2, 15 => 0xaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0fffffcfc0000cccc0000fcfc0000cccc0000ffffffffffffaaaaaaaaaaaaaaaaaaaa00000000000000000f0f0f0f0f0f0f0ffcecfcecfcecfcecfcecfcecfcecfcec03030303030303030000000000000000ffffffffffffff000000000000000000
  | 3, 0 => 0xffaaffaaffaaffaaffaa0000ffaa00000000ffffffffffff0000ffffffffffffff00ff00ff00ff00ff00ff00cc00cc0000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaffffff0f0fffff0f0aaaaa0a0aaaaa0a0f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0
  | 3, 1 => 0xf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffff000000000000aaaa000000000000fffafffafffafffafffafffafffafffa0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000fffffffffcfcfcfccccccccccccccccc0303030333333333030303033333333300000000333333333333333333333333
  | 3, 2 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffccccccccff00ff00cc00cc00ffaa000000000000ffaa000000000000ff00ff00ff0fff0fff00ff00ff0fff0fffaaffaaf0a0f0a0ffaaffaaf0a0f0a0fffffffff0f0f0f0fff0fff0f0f0f0f0ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00
  | 3, 3 => 0xfffcfffcfffcfffcfffcfffcfffcfffc00000000030303030000000003030303ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000fffffffff0f0f0f0f0f0ffff000000000000
  | 3, 4 => 0xff00ff00ff00ff00ffffffffffffffffffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffff0000ff000000ffff0000ff000000ff00ffffff00ffffff00ffffff00ffff0f0f0f0f000000000f0f0f0f00000000000f000f000f000f000f000f000f000f
  | 3, 5 => 0xff00ff00ffffffffff00ff00fffffffffffffffffffffffff0f00000f0f000000f0f00000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0000000000000000000000ff000000ff000000ff000000fffffff0f0ffff0000fffff0f0ffff0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 3, 6 => 0xfffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000fffffffff0f00000fffffffff0f00000ffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00fffffff0f000000000fffff0f000000000fff00000fff00000fff00000fff00000ffffffffffccffccffffffffffccffcc
  | 3, 7 => 0xfffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00000000000000000000ff00ff00ff00ffffff0000000000000000000000000000
  | 3, 8 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffff0000f0f00000ffff0000f0f00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x403808100650200c04080028100e0200819408050100400a040180802005
  | 6, 0, 0 => 0x388804190600180e21100301e0060f808180f0f00181404038081e1d60383c021a090018081c0d8301e0060201c180e0d019808020c860280060201c2e020601980807010581800602054040c07801814040103c021460981c040109001822100603c1c0d60201c040c05801814040380812016
  | 6, 0, 1 => 0x103c3a1409001808020c820280060981052020600180807010c05e0061701c040c0700185a1f010301c006020b0560f0700180e02078a82400602044040f00801808290103c020060201c040c1400180827010301c0060201c0426008018080701094100060380818240900180e021183c24006
  | 6, 0, 2 => 0x201c043e00801808031e8301c0060201c043c070ed8083a010301e39602008180f070e1808070803c02006110a4040c0780180803010306e0060201c040c1b00186a020603c62006020d0040c0700180807010cc02006020c8180f18801814070103c021260200818300a00180803010385e006
  | 6, 0, 3 => 0x201c32010d00180e220103c020060201c04082380188c0403808020060200812010a0018080701004003b601808180e0900188a020603c8800602008180f218018081c01094180060380818300900180807011081c41603808800f090018140414808180f6038081e3f0900180e020c82024006
  | 6, 0, 4 => 0x201c0453008018a4070103c020d6050100e020c805808072883c020062813c040c0700189c07010301e0e6021344a0c07001808070100400416020081e1d0a00180807260081800625808180f0900180e02250742400603924040c07835826071100818006020a4360c0780180e022403c1c006
  | 6, 0, 5 => 0x501c44020603d8040c07838b80060201c040c1b819808290108c1e0060216c040f008e58040f00850240060200cb40c0700180807011641c58602008180e0a01980e0204804240060201c045717801808070d83c02006050100e0206159808072a83c020060201c040e178198080701030a8006
  | 6, 0, 6 => 0x201c400f00801822020603c88006098100e010d0018ba640603c1c3960212c040c0780180e0206038240663181c040c070358c403011841c006300100e0200801808290103c5e00603808321d09001808071e8301c0662f8100e02060398085e0103c020060200c040c0700180e5d0103c02006
  | 6, 0, 7 => 0x213c042b070018080701004dc006021b40e02008018080701094020060201c18240d001814041a008180e6098100e0215001808073603c020060201c046b071058080701030d40660201c04690080180868010301c0060399c440206001808023303c1c00632808180f07001826040380846006
  | 6, 0, 8 => 0x2008180e3a00180873011c81c006050100e0f008698080701030e20060201c040c38001808072d0301c06603840180f2200180e22100301e0060200832010a001852020603c240062e808180f1880180807078a83400603888042307801814130201c040160201c04013780180851128301c006
  | 6, 0, 9 => 0x201c040c3c0018080701030ae0063b87c040f008018260701074240060201c040c3b00180807010301c0660201cc80f00801844020603c28006050100e02078a980807010c002006038081875090018ba02128301c00603888040f17801808071e83c02006050100e02060918140403808460f6
  | 6, 0, 10 => 0x201c040c3f0018080306038340060201c18300d001808030b808180060201c9e020080180e02079f4240060383c3a1a0900180802079f028006038083201090018080213004280063101c04610701988c0403808100060201c040c3d8018ba023d03c1c39603808180f3c8018080701020003b6
  | 6, 0, 11 => 0x50100e02060c180829010641800603a14040c07801814070103c3a126050100e020c82180807012101c586020a4040c0780180e550603c8800602114040f00801808070103c1c8360201c040f410018084f0d8301c0060201c048107019808074003c020060201c040123801808070d9fc1e006
  | 6, 0, 12 => 0x200818240a001808021183c28006038081889090018080f0086828006440100e020080182604038083a0060201c0424178018c00a0201c040160201c12010d0018080701030ea0060200c040c07019808640603c620060981004010a0018140401808180e60201c04870700180e020603c1c866
  | 6, 0, 13 => 0x1a81c040f0080180802078a828006038081e8b090018080707874340060201c043c07019808071903c02006021904a0c070018088a010301e0e608808840f070358084f0103062006
  | 7, 0, 0 => 0x1dc08070103c020070000818260705024007000100e0207a545e007000100e8d0783834587000100e0206250dc00700010040c07a4c28007000100e0207a485e007000100e02488385e007002400807010301c0070004c0802070bc28007000100e200603c1c007000100e020603d1e00700010048e06038280070014822020603c1c0d7000100e17012341e587000100e020603d18007
  | 7, 0, 1 => 0x102e02078bc28007001801404038081c2f7000100e020603d3a007000100e020603d38007000100e024d8301c007000000e22010301e006000280807011081e0e7002680e020603c1c0070001c42020603c24007000100e020c830620070004c08074c80818007000113007010301c007000280807010301e977001880803010301c007000100e020603d2c007000100e02048dc02007
  | 7, 0, 2 => 0x100e0206039480070011808070b80818007000100e0206038825870004c08070103146007000100e02510f01c0070004c0807010dc5e007000100e02062841c007000100e020603d40007000100e0206038009f7000100e1701030003b700010040c07a5428007000100e02470306e00700010040f1b804280070001c9e020603824007002780807010301c007000100e200c8301c007
  | 7, 0, 3 => 0x4c0802060dc2800700118080706038340070001c040c0711c24007002a808070103c02007000100e024683c1ca97001480e022103c1c0d7000100e0207aa05e007000100e020603d4e007000100e02062981c007001801404010301c14700010040c0705000a570001c2e22010301e007000100e0c07068003b7000280807010ac1e0e7000280807010f01e0e7000101e0e1786828007
  | 7, 0, 4 => 0x100e0f1b8bc3400700010040c07aa028007002d00807010301c007000116602128301c007002c80807010301c007000100e020783962007000280807080301e0e700010047a07838280070001c040c07ac024007000100e020603d5e0070001c04ae0603824007000100ead010301c0070001038020603c00397000100e02560301c3b70001c040c0787424007002ac0807010301c007
  | 7, 0, 5 => 0x100e020c831760070018804610783828007000100e020603c1cba7000100eb9010301e0070001d3222010301e007000100e1701030004170002808070103c020070004c0807010301c067000109e02061c81c007001801404038081837700010b6020603c1cb87000116e020603c1c397000100eb60603c1c0070002808075a8301e0e700008180f4b85024007001480e021e03c1c0d7
  | 7, 0, 6 => 0x4c08070d8301c007001180e02610301c007003040e020603c1c0070001c048e0603824007001dcba020603c1c007000118007010301c0070004ca407010301c0d7000100e020603800bf7000100e0c0706800417001480e100603c1c0d7000100ebe0603c1c007000100ebd010301e0070004c0807288301c00700010180f1b86828007000100e023d03c6e007002f0a407010301e0e7
  | 7, 0, 7 => 0x100e020603996007001880e023083c6e007000100e49010301e007000280807010301c3b7000100e0207b285e007000100e320603c6e007000280802078385e147000100e02648301c0070001004c8078398e0070001c040c07a4c24007000100e1c0103c5e007000100ec6010301e007000100e02060398a0070001d88020603c240070004c0e02070bc2400700011864f010301c007
  | 7, 0, 8 => 0x100e020603800ce7001480e0c07838340d70002808070c8301c1a70001c040c07a54240070001c040f1b804240070001c42020603c000d70001038020603c280070001c2e02078bc24007000100e170d8301e0070002808074c808180f70004c085b010301c397000288c0403808180e70004c040c0705024007003340807013301e0e7001480e17010301e0d70002808070b808320c7
  | 7, 0, 9 => 0x1880e3d3083c1c007000100e020c8308800700010bc021e03c1c007000100e643d03c1c00700010b617010301e3970005c040c0785024007000100e3d0c8301c007001801407010301c127000280807010301ea370001c040f5407424007000d40e020603c6e0070002808070103c6e2f70001c1e0e1786824007000100e0207839a0007001180807010301c067000119e020603c1c007
  | 7, 0, 10 => 0x260403808020060001c040c07839ac0070014808070103c02007000280807010301c417000100e020603daa00700011a802128301c00700010b60c07838343970002808020603c6e147000100e02130385e00700010040c6983828007000301e0e0d050240070001c047a07838240070004c0e5d010301c0070002808d203808180e7000100ed1100301e0070004c0e02060dc24007
  | 7, 0, 11 => 0x100e020634c6e0070001c180f1b86824007000100e02063701c007000100e0206039b600700028080701368180e70001cba17010301e007001dc3e020c8301c007000100e0207874240070004c0807011ac1c0070004c080701031b2007000102202078385e0070004c085e010301c007000100e020603800d87000100e02420301c007000100e640c8301c007000100e020603dae007
  | 7, 0, 12 => 0x1dc40c078382400700010bc0c0783834007000100e02060986e00700000080707804340060001c040c07839c20070004c080770008180070001166023903c6e007000100e02078c402007000280807288301e0e70001cba0c078383400700010bc17010301e0070001c0419062a024007000100e0c07839be007000100e020603dbc00700010040c0780428007000100edd010301e007
  | 7, 0, 13 => 0x100e02063a0003b7000100e0207a5c5e0070001052020603c6e00700000080701030480060000008070108c1e006000100e0206039ce007000100e3d3903c1c007003980807010301c007000100e020603dca007000100e020cb9018007000100e210106418007000280e02078385e127000100e0c07b6434007000100e201e03c1c0070002808070d8301e0e7000100e0207839c6007
  | 7, 0, 14 => 0x10040c07839e2007003c0040c07839de0070004c0807100301c00700028040c0783828127000100e021e1a41c0070001c38020603c240070001052ee010301e0070018008070b80818007000100e02063b41c00700011d807010301c0070004c08070124c5e0070004c08070103062007003ac0e5d010301c0070001022020603c6e007001880807010301c067003a8040c07839d2007
  | 7, 0, 15 => 0x4c08070103010007000100e020c83160007000100e02063e41c007001480807010301c41700011f0020603c1c007000100e0c07839ee007000100e020603dec0070000008070103c540060001004420783828007000100e1f0103c0200700010040c7a83828007000100e027a03c6e0070018008070603834007000100e020603de6007000100e170108c1e007000100e020603de4007
  | 7, 1, 0 => 0x100ec4010301e007000100e021e03d7600700010b61b0603c1c397000100e10078385e007000280e5d010301e0e700010042b07838280070001004190625c2800700010043c0783828007000100e0f498bc3400700011f8020603c1c007000100e0c078c434007000280e020603c6e1270001c040c6983824007000100e02063ec1c007000100e17100301e007000100e020cbe81c007
  | 7, 1, 1 => 0x10200c0783828007000100f01010301e007000280807010301ed9700028085e010301e0e700400084f010301c0070001c040c1303824007000100e02060cc6e0070018c0807010301c007000001404038081e016000100e1701030d200700010040c7f83828007000100e0207bf85e007000100e990108c1e007002cc04720783824007000100e022103c6e007000100e020603dfa007
  | 7, 1, 2 => 0x12081c010301e007000100eee0103c02007000100e1701094180070001206020c8301c007000100e5a0c8301c007000100e021583c6e007000100e021e03c6e0070004c0807010317600700044040c0783824007000100e020603d24007000100e03010301c007000100e0c3483834007000100e02062441c007004080807010301c0070001c040c0780424007000100e020603c3c007
  | 7, 1, 3 => 0x100e020c8dc02007000100e17010645e007000100e020603e0c00700010da070603834007000100e02070bc003b7000100e3a010301e007000100e250603834007000100e100603c6e007000100e02060cc8800700010040c0783a0a007000100e1701030dc007000100e020603800a5700148bc020603c1c0d7000100e0207aa03a00700010da070b8081800700010048d0783828587
  | 7, 1, 4 => 0x100f0a010301e0070002808070103d262f7000100e020791002007000280807010301e317000100e0c07aec34007000100e990103c5e007000100e020c83048007001180807010385e0070016cba020603c1c397000100e0207c245e007000100e02840301c007000b40807010301c007000100e0c07068dc007000100e020603801077000100e020c8312a0070002826040385c040c7
  | 7, 1, 5 => 0x1c040c07c34240070001132020603c2800700240140403808180e700118080206038280070001218020603c1c0070001c04420783824007000100e020642c1c007000280807100301e0e7000102e020c83028007000100e02060f86e00700010040c07050003b70001c040c07a5c24007000282604038301c1a7000100e024683c6e587000100e19070bc34007000100e020780400397
  | 7, 1, 6 => 0x10040c1325c28007000100e020c83150007000100e02898301c00700028080701030d20e7000100e020783a24007000000807010641000600010e607010301c0070004c080701030880070001d6e020603c1c0d7000100e020603e22007000100e02064401c00700010320c07068280070004c08071e8301c007000100e028783c1c007000100e02078bd460070001c040c0783a1c0d7
  | 7, 1, 7 => 0x100e02064601e007000100f17010301c007001480e200603c1c0d7000100e020603801167000293c0403808180e70001004720783a2a007000100e02070bc0041700010040c07a8c28007001dc084f010301c007000100e02060dc003b7000000e0207874240060001c042b078382400700010040f1b8bc280070001c043c0783824007000100e020603e2800700028080701030100f7
  | 7, 1, 8 => 0x1480e02061a41c0d7001dc261f010301c00700028080701094180e700010040c07050004170046c0807010301c007000100e020603a340070001c200c0783824007000000803010301c006000100e19060dc340070001c44020603c6e007000100e1701064100070004c0807320301c007000123207010301c0070000008070103060006001180807010306e00700178ba020603c1c007
  | 7, 1, 9 => 0x1c048d0783824587000100e51078385e00700044040c07838000d7000280807010301ebb70004c0e02062a024007000100f1d010301e00700028080756808180e7000100e020603d94007000100e0207c705e0070018808070103c02007000280807010301c6e7000100e020603800067000100e0c0791034007000103e020603c6200700028086d03808180e70001c44ee010301e007
  | 7, 1, 10 => 0x100f24078385e0070004c08071080818007000100e02060dc00417000100e1b078385e007000100e020780424007000100e02918301c007001dc3e17010301e007000100f220b8301e0070011808071e8301c007000100eee0603c1d217001480e02078385e0d70001c040c9003824007000100f1f010301e007000100e020780428007000280807010641c2f70004c0807010323c007
  | 7, 1, 11 => 0x100e029503c1c007000081e0e178502400700010360c0783828007001783e020603c1c007001480e020603d760d7000125207010301c007001dc3e0c078383400700148040c07838280d70002808020c8301c147002a80e020603c88007000100e1c010641800700010a20c0783828007000100e17014a01e007000100f27108081800700174040c0783800397004980925010301e0e7
  | 7, 1, 12 => 0x100e510603c6e007000101826070682800700010bc200603c1c007000103e02128301c0070001d32020603c24007001180e0206038240070001c052f0783824007000100e02970301c007004b40e21010301e0070001c2e020c830240070001c180f5406824007000100e020603e58007001880e029583c1c0070001c040c07048003b700010b602078385e397000102e020609828007
  | 7, 1, 13 => 0x100eee1583c1c0070001c040f1b8bc24007000100e1b0603c6e007000280807010301e447000100e550603c6e007000100e020603e660070002808071e8301e0e7004c80f310603c1c0070004c0807010316000700012600c07838280070001022020603c1c007001480e020603c6e0d7000100e027a03d2a00700028080701064183770001c320c0706824007000100e4f0b80818007
  | 7, 1, 14 => 0x100e4d0c8301c007001880f380103c1c00700008180f1b8502400700010040c07cdc28007000100e17012b81800700010b6070103c02007000100e17010308e007000100ed1010301e00700010040c0783a6c0070001cba02078385e0070004c08020625c28007000126a020603c1c00700010bc02061a41c0070001c040c07a8c240070001c04610783a68007000100e4f0603834007
  | 7, 1, 15 => 0x100e0c07ac034007000100f010103c020070001006020c8301c007000100eae0603834007000100e020603e7600700174040c0783828007000100e024683c02007000100e0c0711c340070001c040c0704800417000100e020603e74007000280807320301e0e70001022020c8301c00700010b6020603c6e397000000807010240200600010bc02078385e007000100e020603e72007
  | 7, 2, 0 => 0x280e020603d501270004c0807010312600700010bc020603d760070001c040c07d002400700010180f4b86828007000100e02063d41c007000100e02078052a00700010040c07b6428007004fc0807010301c007000100e0206478004170004c08072d0301c007000000802078042800600010040c07cf828007000100f3d0103c02007000100e020603e7800700028ee1f010301e0e7
  | 7, 2, 1 => 0x1c040c07d2024007000280802060981c1470001ca20c07838240070051c0e020603c1c0070001cba020603c6e007005180807010301c417000100e0c0783a8a007001800807010385e0070001c040c0704a8800700010040c0786028007000100e020603e1a0070050c08070103c0200700011862c0603c1c007000100eee0603c1d4270004c080701031280070004c0941010301c007
  | 7, 2, 2 => 0x1c360c078382400700010bc020603c6e0070000008070103c3a006000100e020c8312e007000100e021e03c1c007000100e20061a41c0070004c0807010312a0070004c0807010dc0200700010040c07d28280070004c08070b8085e007000100e020603e9200700028080710808180f7000100e0207804000d7000100e02468301c3b7000280e020c8301c127000100e170123818007
  | 7, 2, 3 => 0x100e02060f92a00700010040c07d3c2800700010054e0783828007000100e20078385e007000100e0c07a4c3400700010054d06038280070004c0817010302800700010b6640603c1c397000100f4c010301e007000100e020603a960070004c0807070bc3400700028080727808180e7000100e8e0603834007000100e02078c45e007001480e020603c880070018008020603828007
  | 7, 2, 4 => 0x1800807010306e0070001c040c07d4c2400700010040c07a3028007000100e02060381a3b7000280807010301c4770011808072d0301c0070004c080c0706828007000100e020603dfc0070004c0807011e81c007000100e020c8f01c00700010040f498bc280070001c040c0783aa55170016c040c0783824397000100e02065401e00700010040c078c4280070004ca007010301c007
  | 7, 2, 5 => 0x2808020603d2e147000100e02060dc48007000100e021183c6e007000100e02ab03c6e007000100e99010301f557000100e200603d760070018014040385c040c70004c08070103150007000280807010301eb07000100e0c07a543400700012a807010301c007001dc081c010301e007000100e0f1b8043400700010400c0783828007000100e02348385e007000280807012b8180e7
  | 7, 2, 6 => 0x807010301c066000100e020603ab20070004c0807060dc34007000100e02061a576007000100e02065601c007001882607011841c00700010040c0403c28007000100eee0108c1e007000100e02070bd4800700010040c3483828007000100e17011e81e007001801404038301c1a700012ae070103c02007000100e100c8301c0070001186070103c020070001cba640603c1c007
  | 7, 2, 7 => 0x178040c0783824007000100e020603ec2007000100e02078dec0007000100f5f0603c1c007000000e020780424006000100e02070bcdc007005780807010301c007000100f5d0603c1c007000100e7a078383400700010da07010385e007000100e200603c6e007000100e29010301e007000100f5c010301c007000100f5b010301e007000100f5a0b8301e007000100e02128385e007
  | 7, 2, 8 => 0x280807010301e93700011d607010301c0070001c3e020603c88007000100f62010301c00700010da020603828007000100e02061a46e007000282604038081c2f70001004250603828007001880e17011841e007000100e020603e1200700028080701238180e7000100e0207aec5e007000100e1b0603d600070001c040c07b6424007000100e02078dc54007000100e0c07aa034007
  | 7, 2, 9 => 0x100e02065988e007000100f65010301e007002d0080206038280070001c040c07d9024007000100e02061641c007000282604010301c147000100419070bc28007000100e02060992e0070004c08070e0081800700010b6020603d6039700010040c07aec2800700010b6020603c62007001880e610783834007000100f630603c1c007004c808070103c0200700010040c07050dc007
  | 7, 2, 10 => 0x100e02060dcdc0070001022022103c1c007000100e020603ed40070004c0e17010302400700011a407010301c00700118c407011841c00700010da07010306e007000100e990106418007000100e02128306e0070002808070103c6e0170001ed2020603c1c007000100e020603ed0007000100e020603ece0070002808070b8081e2f7000100e02060246e007001800e020603824007
  | 7, 2, 11 => 0x100e3d078385e007000100f6f010301e00700012dc070103c02007000100e02b683c1c007000100e020c8314600700028260403808183770007c040c0783800b870004c0e0c0706824007000100e020c8dc5e007000100e02510301c0070001c040f498bc24007000100e020603ed8007000280817010301e1470001c040c078c424007000100e02b583c6e007000280807078385e1a7
  | 7, 2, 12 => 0x10b602128301c007000100e0c0783aea007000100e02065d01c007000100419060dc28007000280807010301ea87000100e020603e800070004c08b3011c81c00700012e60c0783828007000100e0c0783ae4007000100e02b883c02007000100e22010301e007000100e02079105e00700028080c0783834147000280807011e81e0e7000100e020603ee00070001c400c0783824007
  | 7, 2, 13 => 0x1022100603c1c007000000829010301e0060004c08070103002007000109e020603800397000100e020603e9000700010040c0791028007001180807012041c0070001c040c0403c24007000100e020603c1d787000107a0c07838280070001c040c3483824007000100f77010301e007000100e1701031a6007005d8085b010301e0e7000100e020603e38007000100e020603a88007
  | 7, 2, 14 => 0x100e020783af6587000100e17010304c007000100f240603c1c007001dc3e02078385e0070004c0803010301c007000100e1b0603c1c007000100e17015e818007000116617011c81e0070002808070603c6e1a7000100e0c6983834007000100e02060380179700028c407011841e0e70001166070103c020070004c080701030600070004c0811010301c007000100e64078385e007
  | 7, 2, 15 => 0x100e020603efe007000100e0c1303834007000102217010301e007000100e510c8301c007001dcda1f010301c0070001c040f540bc24007000100e02bf03c1c007001b40e020603824007000100e3d0603c6e007000102e29010301e0070001166720783834007000100e02be8301c0070001c0425060382400700010c80c0783828007000100e020603ef8007000100e020c8301c067
  | 7, 3, 0 => 0x8180f5405024007000100e210103c5e007000282607010301c12700012ae020603c6200700010220c07838340070046c140403808180e70001c0419070bc24007000100e1b0c8301c00700010b6023d03c1c397000100e0c0780434007000100426070bc280070001c040c07aec24007000100f300603c1c0070001c05810783b00007001403e020603c1c007001480e020c8301c0d7
  | 7, 3, 1 => 0x113229010301e007000100f87010301e00700008320c0705024007000100e020603e6e0070004c0807011081c007001dc040c0783b0c007000100e102103c1c0070004c0807c28301c00700010040c0783b08397000100e4f010385e007000100e020603f06007000100e640603c6e0070004c0807010312e007000100e02060dc600070002808070e008180f7000100e020603f04007
  | 7, 3, 2 => 0x1cba023d03c1c007000109e02060382800700010040c0783b18007001180803010301c0070001d7c0c0783824007000100e0c0783b160070001cba020603c1c00700011ba020603c28007000280e17010301e127000100e02066281c007001dc3e020603c6e007000100e020603b120070001042020603c2800700010b6020c8301c3970002808078f808180f7000100e020603b10007
  | 7, 3, 3 => 0x100e4207838340070001c0419060dc24007000100e02c78301c007000100e0c07a5c3400700010040c130dc28007000100e0207ac05e00700010bc020603c1c00700028080701031a60e7000100e17011081e007000280e0c0783834127000100e020603f1c007000100e020603e7c0070004c0807010ac1c0070004c0807010f01c007000100f8d010201e007000100e020c832cc007
  | 7, 3, 4 => 0x100e17010f01e0070001004ae0603828007000100f93010301e0070004c0807080301c007000280807010304c0e70001c040c0791024007000100e513903c1c0070001cba020c8301c00700010040f4b8bc2800700010040c0711c280070001c7a0c0783824007000100f920103c1c0070002808b3011c81e0e7000100e02066441c007000100f900603c1c007000100f1d0d8301e007
  | 7, 3, 5 => 0x1166513903c1c007000100e020603f2e0070004c0807012341c587000100e02cb0301c007000100f95010301e007000100e3c0783834007000280811010301e0e7000100e020603ec8007000280807010301e01700010bc020c8301c007000100e020c831d00070000008070106402006001880807010201e007000100f940603c1c00700010040c07ac028007000100e4f010306e007
  | 7, 3, 6 => 0x108a020603c6e00700010040c7d83828007000100e990103c02007000100e020603b3c00700010040c0783b3b9c7000100e02570306e0070066f3407010301e0e7000100e020603e9e0070007c040c0783b320070201f30020603c1c008000100f270b80818007000100e02060dc8e007000100e02a703c1c007000100e02a68301c0070001cc80c0783824007
  | 8, 0, 0 => 0x86d03808180e003800c40403808e40f07002000000201c04250603800e000201c2e02060201e00800010b607011e81e0e00400026040387c040c0700200004010301e0e0a3bc010000201c05310603c1c00800000080701030100f003800000403808186907001c00045981c040c078dc010009901c040c0783824008000000807100301e0e0038000807010301e0ea90020000403808320c07048010000201c180f070bc34008
  | 8, 0, 1 => 0x100e020ca34180e00400008070f8301e0e0d002000046181ddc0c0783801000050100e020603c1c2f80000014130201c040c0738000807cf808320c07002000000201c0419070bc00e000201c040c0783a680080001c040c3083c1c1200400014520201c040c0783a000770387c040c0783801000000100e020603d7600700010b60701064180e00400008070f85c040c07802000000201c040c071b800e000201c040c0783b08008
  | 8, 0, 2 => 0x100e020603c6e002c40019a0403808180f0700200000050100e0c0783834e002304c0807010301c008000100e020603c1da1004000260403bb8040c070020000403808180f07680010000002808070b808180f7000100e02060981c14004000000401064180e0a001c000403cf4041906038010005981c040c07838240080001004c80603c1c140040000807010301e0ece80200004010301e0e0a000b10000201c040c0783800b88
  | 8, 0, 3 => 0x100e020603d2e1400400008074c808180f1b8020000a0201c3e020603c1d000098100e02060380041800498140403808180f074000a00403808180f070020007702008180f070500100002688040c07838280080004c0807010301c001cc000000403808180f22001c000a026680e020603c1d0003b8100e02078385e00800180140403808180e004000000403808320c1b801c000403808320c070001b000990100eee0603c1c008
  | 8, 0, 4 => 0x802060981c140038000807010301e0e8a8020000403808180f075ec0100003808180f070480058800028080701031980f074000c40403808c20f070020000003808180f5404800e00050100f25010301e0e8001dc0807010301e3700400008c303808320c0700200004038301e0e0d000730000201c0419128301c00800000ee1f010301e0e00380008074cbb8040c07802000040385c040c0780073000cd8100e020603c1c008
  | 8, 0, 5 => 0x4c0807010301c12004000ee042d808180f070020000403e90040c0783801000990100e020c8301c008000100fa3010301e0e004001540403808180f1b8020000a0201ddc020603c1d00005010040c078382800800000080727808180e003800260403808180e0a002000000201c42020603c00e003104c0807010301c008000000e020c8301c120038000e020603c1c12748020000403e342e020603c01000050100e02078385e008
  | 8, 0, 6 => 0x100e17010301e120040000807010301e0ecc802000000201c040c07ac000e00000100e02570301c0070018808070603c1c1a0040000807010f0180f0700200146098100e020603801000000100e02060388e007000100e17010301e1400400008075b808180f07002000040380819a607838010000201c042c0603c1c008000100e020603c1d0e004000c4040385c040c07802000040385c42020603c01000d28100e020603c1c008
  | 8, 0, 7 => 0x2604038081c2f00380008070d8301e0e000e6000000201c048e0603800e00290100e02078385e0080004c085b03808180e004003520403808180f07002001a80201c040c078380100002008180f070518e00800118c40403808180e00400008070603c1c1a090020000002008180f4b85000e003b81c040c0783824008000100e0c0783834140040034e0403808180f070020000a0201c040c0783873000050100e020603c6e008
  | 8, 0, 8 => 0x100e020603c1cef004000000403808180f4a801c00000201c040f1b80400e00000100e170103c5e00700028c40403808180f074000081f010301e0e000e60000403808780f070001b00002008180f070bc28008000002604010301c14003800260403cf4040c07002000042d81c2e020603c0100029010040c07838280080004c080701234180e0040000807010301e0e00486000000201c040c07a4c00e00022cc0e020c8301c008
  | 8, 0, 9 => 0x26040380818370038002604038081881070020000403a34180f0706801000098100e0206038000d8001480807010301e37004000080701032560f07002000000205c040c0785000e00050100e020603c1c12800000c00a0201c040c073801780403808180f07002000000201c1e0e1786800e000201c36020603c1c008000280807010301e0e0a400008070b8091a0c07802000042d81c180f07068010000501c040c0783824008
  | 8, 0, 10 => 0x116607011c81e0e00400008c303808560f070020000403809900c07838010000201c3e02078385e0080004c080701030e40e00400008070b808180f0055600004038081e0e17803590000201c2e020603c000d8000000807010301ea80038000807010301e0ed58020000403808320c0711c0100003808180f070480151800000080c078383414003800000403808f40f07001c0004d501c040c07838010000201c040c078dc5e008
  | 8, 0, 11 => 0x100e024683c1c002c400014042d81c040c0783a00004038081e0e17eb401000023500e020c8301c0080004c0807010301c6e00400026046181c040c07002000040385c040c3903c010000201c22020603c1c008000103e020603c1c1400400008079c008180f07002000043681c3e020603801000000100e0c078dc3400700000c407011841e0e00380008070603c1c1a000360000403808180f1b8c4010000201c040c07839d2008
  | 8, 0, 12 => 0x100eee0103c1c2f0040000807d1008180f070020000005010040c0783828e00050100f3d010301e0e80001208070b808180f004000000403870040c07801c00040387c040c078dc0100003808180f070bc24008000002607010301c120038000807010301e0ec30020000a0201c048d0603c1d0000201e7a020783800588001480e020603c1c120040000807010301e0e0050a0000403830e40f07068010000002808070103c1c2f7
  | 8, 0, 13 => 0x6c0260403808180e004000000459808e40f07001c0004038081e0e17800730000201c40020603c1c008000100e0256064180e004000000a0201c040c078ddc00770201c04190603801000000100e020634c1c007000000e0c07838341200380008ee010301e0e0a0020000a0201c040c078381b0000201c2e1c010301e008000000e17010301e120038000faf010301e0e0900200132098100e0206038010000201c040cd703c1c008
  | 8, 0, 14 => 0x4c08b303808180e0040000807010301e37220020000a0230c0e020603c1d0002d81cba020603c1c008000100e020603c1db30040000e1f010301e0e09002000130201c040c30838010000001022020603c1c007000000807010301e0100380008020603c1c14000e60000403bb8040c078dc01000026c80e020603c1c00800028080701030e40f0740000807d8808180f07002000000201c040c1303800e00668280807010301e0e8
  | 8, 0, 15 => 0x100e02078385e1400400008b30385c040c0780200004010301e0e0a00339000000100e020603d2e007000100e0c3083c1c1a0040036a0403808180f07002000620201c040f070bc01000000280e020603c1c127000100e020603c1c00a8c000a407010301e0e000360000a0201c04190603801000cd8280807010301e0e8006d00807010301e0e00400008070b8081861078020000403808180f1b800730000201c0419610301c008
  | 8, 1, 0 => 0x10040c078382812004000000403808560f07001c00000201c043c0783800e0002178040c07838000d8000136e07010301e0e004000085b010301e0e000e60000777008180f0704801000022cc0e0c0783834008000100e02078385e1200400015320201c040c0783a0006202008180f0705001000098100e4f010301c008000100e020603c1c00db4000000403808840f07001c0007010301e0e0960001000290100e020603c1c0d8
  | 8, 1, 1 => 0x100faf010301e0e0040000e1f010301e0e00036001a7050100e020603c1d000098100e020603800588000100e5d010301e0e0040000004038091a0f07161c000a0201c040c3083c1d0000201c040c078dc24008000100e020603c6e140040000807010301e0edc80200007010301e0e09000730000201c040c0783801b88003c008020603c1c14004000c40403808180f1b80200100098100e0206038010000380b020c0783824008
  | 8, 1, 2 => 0x8070b808320c003800000403808180e000edc0000020081e0e1785000e000201e7a02078385e008000100e17010301e002c4000085b010301e0e0a00200004dd81c040c07838010000201c400c07838000d8000100e024683c1c2f00400014045981c040c0783a0000403c88040c07838010007501c040c07838240080018808071e8301e0e00400009ba03808180f07002000520201c041906038010000216c0e02078385e008
  | 8, 1, 3 => 0x100e02078385e0006c0024c0403808180f07002000042d81c040c078dc0100003808180f0705024008000100e020603d60001cc0000807010301e0e006b2000049e808180f0705001000000100e190603834007000116607288301e0e004000c407010301e0e09002000000201d32020603c00e00001180807010301c007000100e0c0783834002c4000080701030d20e000360000401234180f0705001000026680e020603c1c008
  | 8, 1, 4 => 0x100e02066f81e0e0040025a040385c040c078020000403cf4040c078dc010000201c040c0783800a980201c3e020603c1c002c480008020603c1c140003600004038081e0e17e8401000026f40e020603c1c00800010040c0783b3a14004000080701234180f1b8020000403a642e020603c01000de0100e020603c1c008000000807010301ea3003800ee130201c040c07002000000201c040f1b8bc00e000216c0e020603c1c398
  | 8, 1, 5 => 0x100fc0010301e0e004000085e03808180f070020000403808180f1b8001b0000200818720783828008001dc08070603c1c1a0040000e020603c1d5209002000040387c041906038010000201c040c0783b5a008001dc08070b808180f00400008070b808180f518020000403808180f1ba54010000201f7e020603c1c008000000807010301c0020b800080792808180f070020000403808180f5d8001b00000010040c078dc28007
  | 8, 1, 6 => 0x100e020c8301c001dc0000e02468301e0e09002000040380b020c07838010000201c040c3903c6e008000000e02078385e1200380000040386c180f07001c000461808180f07050010000504c0807010301c0080016c0e020603c1c12004000005203808180f07035c0000050100e020c8301ce002901022020603c1c00800010b607320301e0e00400008c3038081e0e178020000a0201c040c07838b1000bb0100e020603c1c008
  | 8, 1, 7 => 0x1c040c07838240006c00009c203808180f070020000403808180f0700383000051dc0807010301e0e8001480807011081e0e0040026404010301e0e0a0020000a0201c180f07068010000255c0e020603c6e008000118607010301e370040008c0403808320c070020000a0201c2e020603c0100000010b6020603c1c397004c808070103c1c2f00400000020603c1c1409001c00079e808180f07048010000201ddc020c8301c008
  | 8, 1, 8 => 0x7100807010301e0e004003860403808180f0700200013290100e020603801000290100e100603c1c0080001c040c3903c1c12004000000403808180f6c801c000403d68040c078380100000010bc020603c1c007000100e020603c1c00ce4002640403808180f1b80200000000100e020780400c000001cba020603c1c007000000e020603c6e120038000807013e8180f070020000403808320c0700073000023a80e020603c1c008
  | 8, 1, 9 => 0x100e020603c6e010040000807010301ea809002000040385c040c078bc01000022cc040c0783828008000138c07010301e0e00400000130201c2e0206001c00f00201c040c0783801000310100e020c8301c0080014808070b808180f004000ee040f808180f0700200000300100e020603800e006181c040c07838240080001166070103c1c2f00400009c503808180f070020000401030c20f0705001000098100e02060385e008
  | 8, 1, 10 => 0x4c080706038340070018808079e8081e0e004000080701030c20f1b802000000201c040f498bc00e00290100e0c0783834008000000807010301e31003800080701064180e0a002000040380ae20c078dc01000310100e024683c1c008
  | 9, 0, 0 => 0x3b8100e020603c1c008000100e020c8301c0070201c040c0783800588022cc0e020603c1c0080201c040c3083c1c008990100e020603c1c0080001c040c07838240070230c0e020603c1c0080201c040c3903c1c008000100e020603c6e0070201c040c07838000d800010040c07838280070201e7a020603c1c0080201c048d0603c1c008000100e02078385e0070216c0e020603c1c008
  | 9, 0, 1 => 0x201c040c07838240080201c040c0783828008310100e020603c1c0080201c040c07838003980201ddc020603c1c008000280807010301e0e70201c3e020603c1c008000100e0c0783834007000100e17010301e0070201c040c078385e0080004c0807010301c007290100e020603c1c008050100e020603c1c008
  | 10, 0, 0 => 0x100e020603c1c007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000ffff0000003fffff0000fc3fffc000000000000000000000000000ffff0000003f3cfb00000000000ffffffffffc0000000000000000ffff0000003ffcff0fc0ffc00000000ffff003fff00f000003ffc00000cc00d83300d8affffffffff00000000000000000
  | 0, 1 => 0xfc3f03ce3e0f0f0e33c3ce3ce38e338e32039cccccdab332daa000000000000000000000000000000003ffc0fc00ff00fc3fc0fcf000fc3f03c0380ccc0da3030c280000000000fffffffffffffffff000fc3fffce3e0fcf0fb3f3cfbe0000038e000000ff00d83fc0d8f
  | 0, 2 => 0xff8fff8e32039cffffdabfffdaf000fc3fffc0380fff0da3ffcdaffff0000000039c0000000000000000fffffff0000ffffffc00000f000fc3f03cfffffffffffc3ce3cffffffffff00000000003fffffffff0000000ffff0000000000000fc0ffc00000000ffff000000000
  | 0, 3 => 0xffff0000000000000fff0000000039cccccdab332da0000003ffc00000cc00d83fc0fcfff80000000039c0000003fffda0fffffc00000000ffff003fff00f03f003ffffffff0000ffc000ff0000fc3fffcffe0fff0ff3ffcfff000003ffc00000ff00fc3300d8f
  | 0, 4 => 0xffff0000003c3ce30000fffffffe3e0fffffffc3ce3f0000000000ffe00000003ffcff0000fc3fffc0380ccc0da3330daa000003ffc00000ff00d83fc0d8f0000000000039cffffda80000000000000000039cffffda8000000fc0ffc00000000ffff003fff00f
  | 0, 5 => 0xfffffc003f03ff00ff03c03f0300000000000ffffffffffc0000000000000000fffffffffffffcff0fff000000000000000003fff0000000000000fc00ff00003fc0fcffffffc003fffff33ff27ccff275fff0000000039c0000003fffda00000000000039c0000003030c20
  | 0, 6 => 0xffffffffff039cccccdab332daafff03c0fc3fc633333254fcf3d70000000000ffffccccda80000000000000000ffff0000003fffff0000fc3f03ce3fcfcfcfbbc3ce3cfc0ffc00000000cccc003fff00afff0000000039c0000003332da0000fc3f03c039cccccdab030c28
  | 0, 7 => 0x3ffc00000cc00d83fc0fcf000fc3f03cffe3f3f3e77cfde7d00000000000000ffff003fc000f000003ffc0fc00ff00fc3fc0fcf000fc3fffc00000000000000000ffffffffff039c0000003fffda0fff000000000000000000000000fff00000000000ffffffc00000f
  | 0, 8 => 0xfff03c0003001f000f00c003000000fc3fffcfffffffffffffcffffff0000000ffff0000003332da00000000000039cccccda8000000000ffffffffc63ffffffc00025f000003ffc0fc00ff00fc0000000000fc3f03c00000000000000000000003ffc00000ff00d83fc0fcf
  | 0, 9 => 0xffff0000003c3ce30ffffffffffffffffffffc000000fc0fc000000000fff0003fff00f000fc3f03c039cffffdabc3cc2cfff0000000039c0000003fffff0000fc3fffce3e0fcf0fb3ffcfffffffffffff039cffffda8000000fffffc003ffc00ff00fc003f030
  | 0, 10 => 0xfc3803c03ffccffdbf03cc38000fc3f03c039cccccdab332daafc0ffc00000000ffff00333200a000000000003800000003330da00000000000e3e00000003f3cfb0ffffffffffffffffffffc000000fc000000000000ff00003fff00ffff0000000ffffffffffc000000
  | 0, 11 => 0xfff03c0003ffffffffffffffffffff0000000ffff0000003fffff00000000000ffff0000000000000fff00000000000ffffffffffff0ffffffffffffff0000003fffff0000fc000000000ffff003ffc00f000fc3f03cfc00ff00fc3c00e0c000003ffc000000000000000000
  | 0, 12 => 0xfc3f03ce3fcfffffbbc3ce3c000ffc003ffc0000ff03ffc0fc0000fffffffffff000000000000ffc0ffc000000000000003fff000000fc3fffcffffffffffc000000000003ffc0ffffffffffffc0fcf0000000000fc00ff00fc0000000000fc3f03cfffffffffffffffff
  | 0, 13 => 0xfff03c00031c1f030f04c0c3041fff03c0fc3000000000003c31c3000fc3f03cfffff0f0e33c3ce3cfc000000000000cc00003fff00a000003ffc0fc00ff00fc3c00e0ce38ff3fffe039cccccdab332daa000fc3f03ce3e0f0f0e33c3ce3c0000000000ffff0000000000000
  | 0, 14 => 0xfff0000000ffffffffffffffff0000e038030039cccccdab030c28000fc3fffc0380ccc0da3ffcfffffffffffff0000ffffffc00300f000003ffc0ffffff00fc3ffcfff0000000000fc000000003fc0fc0000e038e300380ccc0da3330daa000fc3fffc039cccccdab330daa
  | 0, 15 => 0x38e000000ff00d83fc0d8f000fc3f03c039cc0c0c23030c28000003ffc00000cc00d83300d8a000003ffc00000ff00fc3300d8ffff03c0003fc7f333f25cccf255000003ffc0fc000000003fc0fc0fffffffffffc630000257ffffff000fc3f03c0380c0c0c23330da8
  | 1, 0 => 0x3ffc0fc00ff00fc3fc0fcf000000000000000000003ffffff0000000000039c0000000000000000fc3fffcfc00ff00fc3fc0fcf000003ffc003ff00ff03c03f030000003ffc00000cc00d83300d8a000003f000fc00ff00fc3c00e0c00000000000000ffff00330000a
  | 1, 1 => 0xfc630000254000250000fc3f03cffe0f0f0e33ffcffcfffffffffffc00ff00fc3fc0fcf0000000000039cffffffc000000fffffc003fffff33ff27c03f030000fffffffffff0000003fffff0000fc3f03c039cccccdabc3ce3c000fc3fffcffffffffffff3cfbe
  | 1, 2 => 0xe38fffffff039cfffffff332daffffe33fff2039cccccdab332daa0000000000fc633333254ccd255fffe3f8ff3039cccccdab3f3debffffff8e3f03ffccffdbf33fdbafff000000003ff000000333fdb0000fc3f03ce3fff0ffe3fc3ce3c000fc3f03cfffffffffffffffff
  | 1, 3 => 0xfc3f03c00000000000000000000fc3f03cfffffffffffc3ce3cff8ffffff2039cccccdab332daaffffff8e3f039cccccdab33fdba000fc00000ffe0fff0003ffcfff0000000000ffffffffffc00000fffffffffff039cffffdabfffdaf000003f000ffffff00fc3c3ce3c
  | 1, 4 => 0xffffff8e32039cccccdab332daa0000000000e3e00000003c3ce30000fffffff00000000000000000000fc0003c03ff00ff03c03c03000700071cdfc630000254000250000fc3fffcffe0fff0ff3ffcfff000fc3f03ce3e0f0f0e33ffffff0000000000039cccccda8000000
  | 1, 5 => 0xfc0fffffc00000ccccd83332d8a000fc3f03cffe0fff0ff3c3ce3c0000000000ffff0000003fffff0ffffffffffffe0fff0ff3ffcffffff03c0003ffffffffffc003000fffffffffffffffffffff332daa000003ffc000000000000000000ffffffffff039cccccdabffffff
  | 1, 6 => 0xffffffffffffff0000000000000fc0ffc003f0000ffff03ffff00f00000000000000ffff003fff00f000ffffffffffffffffffc3ce3ffff003ffc0ffffff00fc3ffffff000fffffffffffffffffffffffffffffc003f03ff00ff03c000000fffe338e32039cccccdab332daa
  | 1, 7 => 0xfc3f03c00000000000000000fffffc00000000ffff003fffffffc0ffc0000fc63ffff257fff25ffffffffffffffffffffffffffffe38e338e32039cccccdab332daafff003ffc000000000000000000e38e338e32039cffffdab332daafff000000000000000000000000
  | 1, 8 => 0x3ffc00000ff00fc000000ffffe338e32039cccccdabfffdaafff03c00031c1f0f0f1cc3c31c3ffffffffff039cffffdabfffffffffffc0000ffffffff003ffffff0000000000ffe0fff0ff00000000000000000ffffffff000000000000fc3f03cfffff0f0e33ffcffc
  | 1, 9 => 0xfff0000000fc000000003ffffc0fff03c0fc300000000000000000000003ffc0fffffffffffffffff0000000000fc00ff00fc3fc0fcfffffffffff001fffffffc00300ffffe338e3203ffccccdab33fdba000fc3fffcffe00000003ffcff0000ffffffffc00ffffffffc0fcf
  | 1, 10 => 0xffffffffff039cfffffffffffffffffffffff0000fffffffffffffe38e33fff2039cccccdab332daaffffc3fffcfffffff0ff3ffffff000fc3fffce3e0f0f0e33c3ce3c000fc3f03cfffff0f0e33fffffcff8fff8e32039cffffdabfffdaffffffc003f03ff000000003f030
  | 1, 11 => 0x3f003ffc0ffff0000fc0000ff00001cc71cdfc633333254ccd255ff8fffffff039cffffffffffdaf000fc3f03ce3e0fffffffc3ce3fffffffffff0000ffffffc3c31cf000fc3f03cffe0fff0ff3ffcfffe38e33fff2039cccccdab332daa000000000000000000000000000
  | 1, 12 => 0xfff0000000000000000003c31c0000fc3fffcfffffffffffc3ce3cfffffffffffc630000257ffffff000fc38e300380fff0da3ffcdaffffffc003f03ff00ff03c03f030fc0ffc000000000000003fff00fffffffffff00000000003fffff0000fc38030039cffffdabc3cc2c
  | 1, 13 => 0xffffffc000000ffffffffff0000ffff003fff00f000ffff03fe3e0f0ffe3fc3ce3c000fc3f03cfffffff0ff3c3ce3c000fc3f03cfffff0f0e33c3ce3cffffffffffffff0000003fffffffff000000000000000003fffff0e38ff3fffe039cccccdab332daa
  | 1, 14 => 0x3f003ffffffff0000ffc000ff0e380000000039c0000003332da0000fffffffe3e0f0f0e33c3ce3c000003ffc0fc63ff33fd7fcdfdf1c71cc71cdfc633333254ccd255fffffffffffc633333257ffffff000fffffff0000ffffffc00000f000fffffffffffffffffc00000f
  | 1, 15 => 0xfc3fffce3e0fff0ff3c3ce3fffffff8e3f039cccccdab332daae38fff8e3f039cccffdbf332daafff0000000ffff0000003fffff0000fc3f03ce3e0fffffffc3ce3cfff003ffc0fc00ff00fc3fc0fcf0000000000e3e00000003c3ce30fff0000000ffff0000003fc0fc0
  | 2, 0 => 0xfc3f03c00000000000000000ff8fff8e32039cccccdab332daa000fffffff0000ffffffc00000fffffff8e32ffffffffdabfffffffc00000000ffe00000003fffff0fff03c0003ffffffffffffffffffc0fffffc00000ffffd83fffd8fffffc3f03cffffffffffffffffc
  | 2, 1 => 0x3ffc0fc00ff00fc3fc0fcf000000000000000000003ffffffffffffffff039cccccdabfffffffff0000000ffff0000003fff000000fc3f03cfffff0f0fffc3cffcff80000000039cffffdabfffda0e38e338e3203ffccffdbf332daa000fc3fffc0000fff0003ffc00f
  | 2, 2 => 0xfc3f03ce3e0ffffe33c3ce3c000000000000000000000000000000ffc003f000000ff03c000000e38e33ffff039cccccfff332daa0000000000ffe0fff0ff3ffcff0fffffc000003ff00ff00003f030e38e338e32039cfffffff332daf000fc3ffffe3e0f0f0fffc3ce3c
  | 2, 3 => 0x39cffffdabfffdafe38ff3fe3e039cccccdab332daaffffff8e32039cffffdabfffdaf000000000003ffccffdbc000000000fc3fffcffffffffffffffffffff03c0fc300000f0f1cc3c31c3000fc3fffcfffffff0ff3ffcfffffffffffff0000ff00d83fc0d8f
  | 2, 4 => 0xfc3f03ce3fcfffffbbc3ce3cfff0000000fffffffffffffffff0000000000ffff0000003fffff0fffffc003f0000ffff003fff00f000fc3fffcffe0fff0ff0000000fc0ffc0000fc00fffffc3fff00ffc0ffc000000000000000000000000fc3fffce3e0f0f0e33ffcfff
  | 2, 5 => 0x3ffc0fc000000003fc0fcf000fc3f03cffe0fff0ff3c3ce3cff8fff8e32ffffffffffffffdafe3fe338e3f03ffccccdbf332dba0000000000fc00ff00fc0000000000003fffffc00ff00ffffc0fcf000fc3f03cffffffffe33c3ce3c0000038e00fc00ff00d83fc0fcf
  | 2, 6 => 0xffffffffff039cfffffff332daf000fffffff0000ffffffffffffffff0000000ffff0000003fffffffffffc003f0000000000003f030fc0ffc0000039cccccdab33200afc0ffc0000ffffffffffffff00f00000000000000ffff000000000fc0ffc00000000ffffffffff00f
  | 2, 7 => 0xfff03c0fc3fffffffffffffffffe38fffffff039cccccdab332daafc0fffffc0fc00fffffc3ffffcf0070000000fc6300000000002500000000000fc633333254000000007ffffffffc63ffffffc00025f000003ffc0039cccccdab300d8a0000000000fc00fffffc0000000
  | 2, 8 => 0xffffff00fc0000000fffffffffffffffffffffc3ce3c000003ffc0ffff0000ffc000fc0000fc3fffc00000000003ffcfff000003ffc0fffffffffff300d8afffffc000000000000000000000fff0000000ffff0000003c3ce30fffe338e32039cccccdabfffffa
  | 2, 9 => 0xe38e338e32039cfffffff332daa000003ffc0fc00ffffffffc0fcf000fffffffffe0fffffffffcfffff80038e00039cff00d83fffdaffff0000000001f0000000003000e38e33fff2039cffccfeb332daf000ffffffffc63ffffffcccd25ffff0000000039c0000003fffff0
  | 2, 10 => 0xffffffffffffffccccdabfffffa000003ffc0fc00ff00fc3300d8aff8fff8e3200000000000000000000fc00000ffffffff003c3ce3ce38e33fff2039cccccdabff2fefffffffffff00000000003ffffffffffffffff00000000000000000ff8fff8e320000ff00d83fc0d8f
  | 2, 11 => 0xfffffc00000000ffff003fff00f000fc3f03cfffffffffffffcffcfc0ffc00000000ffffffffff00f000fc3f03cffe0ffffff3c3ce3cfffffc0000039cffff003fffdaffc0ffc0000fc00ffff003ffffcffff03c0fc3001f0f0f1cc003003000fc3f03ce3fff0ffe3fc3fe3c
  | 2, 12 => 0xe38e338e32039cccccdab332daafffe3f8e33039fcccfdaf333daaff8fff8e32039cffffda8000000ffffffffff039cccccdab332daafc0ffc00000000ffff003ffffff000fc3f03cffff0000003c3ce300000000000fc630000254000000fffffc003f039c00cc028032020
  | 2, 13 => 0xff8ffffff2039cffffdabfffdaffff003ffc0ffffcc00d83fffffa000003ffc0fc00ff00fc3fffffffffffffffffc630000254000250000003ffc0fc00cc00d83fc0fca0000000000fc630000000ccd2500000000000fc00fffffc0000000e38fffffff039cccccdab332daf
  | 2, 14 => 0xfc0ffc0000039cffffdabfff00f000ffffffffffffffffffffffff03f003ffffffff0000000000ff0000fffffffe3e0f0f0e33c3ce3f000ffc00000000ffff00000000f000003ffffffff0000ffc000ff0ffffffffffff9cffccfebff2feffffffc0000039ccccc003332daa
  | 2, 15 => 0xe38e338e32039cccccdabffffff000003ffc0fc00ffffffffc0fcf0000000000ffe00000003c3ce30fffe338e32039cccccdab332daa000000000003ff00ff03c03f030000fc3fe3ce3e0fff0fb3ffcfbffff03c000300000000000000000fffffc000000000000000000000
  | 3, 0 => 0xff8fff8e32039c0000003fffda0ffffffffff0000ffffffffffffffc0ffc00000000ffff003c3c00c00000000000000ffffffc00000fe38e338e3203ffccffdbf33fdbafff003ffc0039ccc00d83332daafffffffffffc00ff00fc3ffffff000003ffc000000000003fc0fcf
  | 3, 1 => 0xfff03fffc3fc00ff00fc3fc3fcf0000000000039c0000000000000ff8ffffff2ff9cfffffebffffef000fffffff0000ffffffc00000003f003ffffffff0000ffc000000000fc3fffce3e0f0f0e33c3ce3cfff03c0fc3001f000f00c3c31c3fff03c0fc31c1f0f0f1cc3c31c3
  | 3, 2 => 0xe3fe33ffff039cccccdab332ffa000fc3f03c0000ffff003c3c00c0000000000039c0000000000000fffffc003f0000ffff003fff03f0000038e00039cffffdabfc0d8f000003ffc0fc00fffffc3fc0fcf000fc3f03ce3e0f0f0e33c3ce3cfc0ffc00000000ffff003fff00f
  | 3, 3 => 0xfc0ffffffcffe0ffffff3fffffffff03c000300000000000003000ffffffffff0000ffffffc00000f000fffffff000000000000000000000000000fffffffffffffffff0000000000ffffffffffc000000000fffffff0000000000000000f000003ffc0ffff0000000000000
  | 3, 4 => 0xfc0ffc0000ffffffffffffffffffff0000000fc000000003fc0fc0fc0fffffc0fffffffffffffffcffc0fffffc00000ffff003fff00ffc00000000ffff0000003fff000fc0fffffff0000ffffffffff00f000000000003ff00ff03c00000003f000003f03ff000003c000030
  | 3, 5 => 0xffffffffff0000ffff003fffffffffffffffffc000000003fc0fc0fff000000003ff000000003f030fffffc003f00000000000000000000003ffff00000000ffc000000fff0000000ffffff00fc3fffff0ffffffffffffffffffffffc0fcfffffffffffffffffffffffff00f
  | 3, 6 => 0xffffffffc0fffffffffc3fffffffc0fffffc0000000000000000000000000000ffffffffffffc0fc0fffffc0000fffffffffffffffff03f003ffff00000000000000ff00000000000ffffff00fc0000000fc00000000fc000000003ffffc0fc0ffff03cffffffffffffffe3f
  | 3, 7 => 0xfffffffffffc00fffffc3ffffcffffffffffffc00ff00fc00000000000000000ffffffff000000000ffffffffffffffffffffffffff0ffffffffffffffff00fc3fffffffc0ffc0000ffffffff003fff00f0000000000ffff0000ffc000ff0000000000000000000000000000
  | 3, 8 => 0xfff003ffc0ffff0000003fffff0ffffffffffffffffff003ffffff000003ffc0ffffffffffc000000fff003ffc0fffffffffffffffff000003ffc0ffffff00fc3fc0fcffff003ffc0000000000000000000000000000ffff0000003fc0fc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff4812494ffff5555483fffff0ffffffffff9252aaaab7eaa8b7ffff4812494ffff5555483fffff092492a492bffffffffffd557480fff4812494ffff5555483fffff0fc0ffc92404929ffff003fff00f492257ffc0b484ee00fc3b80fcfffffffffff9252aaaab7eaa8b7f
  | 0, 1 => 0x249fc3f03ce3e0f0f0e33c3ce3ce38e338e32279cccccdab332daa92492a492b9252aaaab7c000000492257ffc0fc84ff00fc3fc0fcf249fc3f93cb7c4eee0ff3938ebc00000000006dad55554815574806dbfd7fffcf7e4fef0ff3fbcfff4902579e406c84ff00d83fc0d8f
  | 0, 2 => 0xff8fff9e726fbdffffdabfffdaf6dbfd7fffcffe4fff0ff3ffcffffff4812494ffff5555483fffff0000b7edb6b0000aaaab7c00000fb6dfebf93ffffffffffffd7febc6db6d5b6d400000000002aa8b7ffff4812494ffff5555483fffff0fc0ffc92404929ffff003fff00f
  | 0, 3 => 0x9240000000ffff5555481557480fffdab6dbfb7deeeeefffbbaff0492257bec02484cc00d83b80fcfff848104106fbd5555483fffda0fffffdb6d4db7bffff003fffb7f03f0036dbfb6d60000ffc000ff06dbfd7fffcffe4fff0ff3ffcfff410257df402484ee00fc3300d8f
  | 0, 4 => 0xfff4812494ffff5555483fffff0249ffffb7fe3e0fafaf7fc3ce3f6db4812494ffe45550483ffcff06dbfd7fffcb7c4eee0ff3bb8fff492257ffc0fc84ff00fc3fc0fcf92492a492bffffffffffd55748092092a08226fbdffffda9557480fe4ffedb6bdb7bffffb7ffff00f
  | 0, 5 => 0xb6dda8003f037b00ff03c03f030fffdab6dbfffffffffffffffff0fffdab6dbfffffffffffffffff0fff4812494db7b5555003fffb70492255b6c0fc84ff00483fc0fcfb6dda8003f4b7b11ff03c47f030fff4812494ffff5555483fffff0b6d4812014b7de444448393aeb0
  | 0, 6 => 0xffffffffffb7deeeeefffbbafff49201406c0482111110006c514392492a492bffffffffffd5574806db4812494ffed5555483fffff0b6dfebf93ff7fefefefffd3eebcfc0ffc92404929ffff003fff00ffff4812494b7de4444483bbaff0b6dfebf93fb7deeeeefff93aebc
  | 0, 7 => 0x492257ffc0b484ee00fc3b80fcf249fc3f03cebe1f1f1e33c7de3cd80b7c92404929ffff003fd700fdb6b7fffebfed6ffaaffffc0fcf6dbfd7fffc9240aaa0b72aa8b7fffffffffffffffffffffffffffffff481249492520000002aa8b70fff481249492520000002aa8b70
  | 0, 8 => 0x9240280003001b000f00c003000ffffffffffffffffffffffffffffff4812494ffff5555483fffff092492a492bb7deeeeeffd112480000b7edb6b0000aaaab7c00000f492257ffc0fc84ff00fc3fc0fcfb6dfebf93f9252aaaab7e828a3c492257bec06c84ff00d83fc0fcf
  | 0, 9 => 0xb6d4812014ffff5555483d7feb06db6d5b6d46dad5555483fffffffc0fd492404929fff5003fff00fb6dfebf93ffffffffffffd7febcffb48124946fbd5555483fffff06dbfd7fefce7e4fcf0fb3fbcffffffffffffffffffffffffffffff2494824914fc84ff00fc15684b0
  | 0, 10 => 0xb6dfab883f27ffccffdbf13fcb8249fc3f03ca7cce4e4eb393aebcfc0ffc92404929ffff003fff00f6db4812494b7c44440483bb8ff06db4812494f7e45450483fbcff0ffffffffffffffffffffffffffffc06d492404929ff55003fff00ffffdab6dbfffffffffffffffff0
  | 0, 11 => 0x6dad5555481557480fffdab6dbfffffffffffffffff092492a492bffffffffffd5574806dbdab6dbf0000aaaab7eaa8b70ffffffffffffffffffffffffffffc0ffc92404929ffff003fff00fb6dfebf93ffed6ffaafffd68ebc492257ffc09000aa00b42a80b4f
  | 0, 12 => 0xb6dfebf93ffffffffffffd7febc49292924abfc8455aa4bffc0fc09242549240ffff555548155748ffc0ffc92404929ffff003fff00ffffffffffffffffffffffffffffdb6b7fffebffffffffffffd7fcf0000024900fc84ff00fc1540480249fc3f03cefedf5f5eb3d7febc
  | 0, 13 => 0x9240280003081b010f00c04300049201406c000000000000280143b6dfc3f03cfffff5f5eb3d7febcfc06d492404929ff55003fff00f492257ffc0fc84ff00fc3fc0fcfffffffffffb7deeeeefffbbafffb6dfebf93ff3f2fafaf7fc3ce3cfff4812494ffff5555483fffff0
  | 0, 14 => 0xfffdab6dbfffffffffffffffff0b6dea3a836b7deccccdab93aeb86dbed7bef42784ccc0da3bb8fff000b7edb6b0000aaaab7c00000ffff6d7ffd4ffffff55fc3ffffff4920012480fc845500483fc0fc06dbe93aeb4b7c4ccc0da3bb8ffaffffffffffb7deeeeefffbbafff
  | 0, 15 => 0x492257bec0fc84ff00d83fc0fcfb6dfc3f03cb7dee4e4eb393aebc492257bec02484cc00d83b80fcf492257ffc0b484ee00fc3b80fcf9240280003483b111f00c447000492257ffc0fc84ff00fc3fc0fcf6db6d5b6d400000000002aa8b7f6dbfc3f4bcb7c4e4e0eb3bb8ffc
  | 1, 0 => 0xfff6d7ffd4fed6ff00fc3fe8fff92492a492b9252aaaab7c00000092492a492bffffffffffd557480fffffffffffed6ffaaffffe8fff492257ffc09129aa55b42a97b4fdb6b7fffebb6d6eeaafffb80fcf000243f900fc84ff00fc3d40e8cd80b7c92404929ffff003fd700f
  | 1, 1 => 0x6dbfc3f4bcffe4f5f0eb3ffcffcfffffffffffed6ffaaffffe8fff82092a492b279ceeeeffd112480b6dda8413fdb7b33ff27c47f030000b7edb6b6dadffffffd55748fa69ee3b836279cccccdab93aebcfffffffffffffffffffffffffff
  | 1, 2 => 0xe38f7fdf7b279ceeeefff332daffffef7fff6b7deeeccfebbbafff000000000048211111000445000ebae378ef2279cccccdab3b2debf7dfbb8e3f27ffccffdbf33fdbaf7d481041427ff445548333fdb0b6dfebf03fe3fbf0ffe3fc3fe3cb6dfebf93ffffffffffffd7febc
  | 1, 3 => 0x6dbfc3f4bc9240a0a0a32aa8b7c249fc3f03cefedf5f5eb3d7febcffaffffff2b79ceeeefebbbafefe79eb38e36279cccccdab33adba6dbfd5b6d4ffe4fff0483ffcfff92492a492bffffffffffd557480fffffffffffffffffffffffffffb6d6c3f914ffffff55fc3d7febc
  | 1, 4 => 0xffffffbef6b7deeeeedabbbafffb6d4812014f3f25050403c3ce30249ffffb7f8240aaaab7e828a3fb6dda8003f037b00ff03c03f030007000618d90420000254000250fffffffffffff6fffafffffcfff249fc3f03ce3e0f0f0e33c3ce3c9248220822b7deccccda9112480
  | 1, 5 => 0xfd2fffffc0b58ceeeefc3bbafcf249fc3f93cffe4fff0ff3d7cebc2494812014efed5555483d7feb0fffffffffffff6fffafffffcfff92492a492bffffffffffd557480fffffffffffffffffffffffffffdb6b7fffeb9252aaaab7ea80b4fefbef7bef6279cccccdabbbafff
  | 1, 6 => 0xffffffffffffffffffffffffffffc0ffc926b4929ffff03ffff00f48025492404929ff55003fd700fb6dffffb7ffffffffffffd7febffff6d7ffd4ffffff55fc3ffffff249ffffb7fefedfffffffd7febfb6dda8003f037b00ff03c03f030fffeb3aeb6b7deccccdabbbaffa
  | 1, 7 => 0x249fc3f93c9240aaa0b72828a3cfdbffdb6d44929ffff003fffb7ffc0ffc92404929ffff003fff00f6db6d5b6d46dad5555483fffffff3cf3bcf3bb7deeeeefff332daaffffffffff9252aaaab7eaa8b7ff3cf3bcf3bfffffffffff777daafffdab6dbf9252aaaab7eaa8b70
  | 1, 8 => 0x256db400000aa00b4000000ffffeb3aeb6ffffdddddabfffffa92402800030c1f050f08c143080ffbfffbef66fbdffffdabfffffffffffdb6d4ffffffff483ffffff0009024928ffe4fff0ff155448092492a492bffffffffffd557480ffffc3f4bcfffff5f5eb3fffffc
  | 1, 9 => 0xfff4812494ffff5555483fffff049201406c000000000000280143492257ffc0fdadff55fc3fd7fcf00000000006c845500481540480924b7edb6b001baaafb7c00300ff7deb38e3627ffccdddab33fdba6dbfd7fffcffe4fff0ff3ffcfff492b7fffebfc84ffaaffffc0fcf
  | 1, 10 => 0xefbfffffff279ceeeefffbbafff6db6d5b6d400000000002aa8b7ffbef7ffffbb7deeeeefffbb2fefffffd7fffcfffffff5ff3ffffff6dbfd7fffcf3e0faf0f73ebcf7f249fc3f03cefedf5f5eb3d7febcffcfffdf7bffffffffffffffdafb6dda8003f037b00ff03c03f030
  | 1, 11 => 0x3f0036d94b6d60000fc0000ff000014c514948213333254445005ff8fffdf7b6fbdffffffffffdaf249fc3f03ce3e0f0f0e33c3ce3c492b7edfeb0000aaaab7c28014f249fc3f03cefe4f5f0eb3d7cebcebae77fff2b79ceeccfebbb2fefb6d481201492520000002828a30
  | 1, 12 => 0x492000048000000000000280140fffffffffffffffffffffffffff6df6d5f7dd90420000256aa8b7f6d8fd79e706fa4fff0da3ffcdaf24948000140129005500003f030fc06d4924049295555003fff00f6db6d5b6d400000000002aa8b7fb68feb98326fbdffffdabd7fcac
  | 1, 13 => 0x92a492b0000aaaab7c000000ffffffffffdb7bffffb7ffffb7f249febf03fe3e0f0fae3fc3ce3cb6dfc3f93cfffffff5ff3d7febcb6dfebf93ffffffffffffd7febcfff6d5b6d4ffff5555483ffffff6db481249400000000002aa8b70efbff7fffeb7dceeecffbbbafff
  | 1, 14 => 0x1b001249424840000480000ff0f3c4010410b7de4444483332da0249ffffb7fe3e0fafaf7fc3ce3f492257ffc0fca5ff11fc3fc5fcf0c30c430c448211111000ccd2556db6d5b6d448211111002eedb7f00025492400000000000000000f924b7edb6bffffffffffd55748f
  | 1, 15 => 0x249fd7fb7ce3e0faf0f73c3ce3ff7dfbb8e3f27decceedbf33adbae38f3b8e3b279ccceedbf332daa6db48124946dad5555483fffff0249febf93fe3e0fafaf7fc3ce3cfff6d7ffd4fed6ff00fc3fe8fff6db4812494f3e05050403ebcf70fff4812494ffff5555483fffff0
  | 2, 0 => 0xb6dfc3f03c9252a0a0a32828a3cffcfffdf7bb7deeeeefffbbadaf924b7edb6b9252aaaab7c00000fffffffbef6ffffffffdabfffffffdb4812494ffed5555483fffff092402800036dbf555f48d557480fd2fffffc0fdadfffffc3ffffcfffffebfdbfffffffffffffffffc
  | 2, 1 => 0xdb6257ffc0fed6ff00fc3fc0fcf000000000000000000000000000ffffffffffb7deeeeefffbbaffffff4812494ffff5555483fffff0249fc3f03ce7e4f0f0eb3c3cebcff8dab0c326fbdffffdabfffda0f3cf3b8e3b27ffccffdbf337daa6dbfd7fffcdb60fff0b73ffcb7f
  | 2, 2 => 0xb6dfebf93ffbfbfffff7fd7fe3c6db481249492400000002aa8b70000928002b000000aa03c000000e38e33cf3b279cccccfff332daa6dbd836dbcffe4fff0ff3ffcff0b6dda80014037b00ff00003f030e38e338e32279cccccdab332daa249fc3f93fe3e0f0f0f7fc3ce3c
  | 2, 3 => 0x6dad5555481557480f7dffbff3fb7deeeeefffb3afbeffffffbef6ffffffffdabffffff92492a082b27ffccffdbd1174806dbfd7fffcffedfff5ff3ffffff49203c0fc300000a0a14c280143ffffd7fffcfffffff5ff3fffffffffffffffffed6ffaaffffe8fff
  | 2, 4 => 0xb69febf83eeffdfffffbbd7febcfff4812494ffff5555483fffff000000000006dad5555481557480fedffc927f4b7bffff03ffff03f6dbfd7fffcffe4fff0ff3ffcffffc0ffedb40fdadfffffc3fff48ffe4ffedb6b9252aaaab7eaa800f6dbfd7f6fce3e0f0f0e33ebcf7f
  | 2, 5 => 0x492255b6c0fc845500483fc0fcfb6dfebf93ffff6fffafffd7cebcffcfffdf7bffffffffffffffdafe3de338e3f27deccccdbf332dba92492a492bfed6ffaaffd540480492257ffebfc84ff00ffffc0fcfb6dfebf03cffffffffeb3d7febc492257bec0fc84ff00d83fc0fcf
  | 2, 6 => 0xffffffffffb7deeeeefffbbafff000b7edb6b0000aaaab7c00000ffff4812494ffff5555483fffff0249480001400000000000028030fe4ffedb6bb7deeeeefffbba48ffe4ffedb6bffffffffffffff48f92492a492bdb7bffffb7d557000fc0ffedb6b4929ffffb7ffff00f
  | 2, 7 => 0x49201406c06dad55554817d75c3e38f7fdf7b279ceeeefff332daffd2fffffc0fdadfffffc3ffffcf007000208490420000000000250000000000048211111000445000007b7efbef9042aaaab7c00025fdb6b7fffebb7deeeeefffb92fcf90092a4900fdadfffffc1557480
  | 2, 8 => 0x92492a492bffffffffffd557480fffffffffffffffffffffffffff0360036dabb6d60000ffc000fc06db6d5b6d400000000002aa8b7fdb6b7fffebffffffffffffd7fcffffffdb6d49252aaaa002aa8b7ffff4812494ffff5555483fffff0efbeb3aeb6279cccccdabbbaffa
  | 2, 9 => 0xe38f3bcf3b279ceeeefff332daa492b7fffebfc84ffaaffffc0fcf6dbfffffffffe4fffafffffcfffff86d79e506fbdff55d83fffdaf9240000000001b0005000003000e38e77df72279ceeccfeb332daf000b7edb6b4821bbbbb7c44500fefb4812494279c4444483bbaff0
  | 2, 10 => 0xfffffffffffffffffffffffffff492257ffc0fc84ff00fc3fc0fcfff8fff9e720210aaaa92aaa892fb6dfe9b014ffffffff483d7febcebae77bef2279cccccdabbb2fefffffffffff9252aaaab7eaa8b7f6db6d5b6d400000000002aa8b7fff8fff9e726e94ffaadabfe8daf
  | 2, 11 => 0xffffffffffdb7bffffb7ffffb7fffffebfdbfffffffffffffffffcfc0ffc92404929ffff003fff00fb49febf93cffedffffff3d7febcfffffdb6d4ffffffff483fffffffd2ffdb6c0fdadffff483ffffcf92403c0b43001b0a0f14c003003249fc3f03ce3e9f0f5e33c3fe3c
  | 2, 12 => 0xf3ce338e32b7deccccdab332daaf3ce3b8e33279fcccfdaf333daaff8fff9e726fbdffffdabfffdafefbef7bef6279cccccdabbbaffffc0ffc92404929ffff003fff00fb6dfebf93ffffffffffffd7febc004000410990420000254000000b6dda8003f035a00ee03c03a030
  | 2, 13 => 0xffaffffff2ffbdfffffebffffeffff6d7ffd4ffffff55fc3ffffff492257ffc0fc84ff00fc3fc0fcfffffffffff9252aaaab7eaa8b7f492257ffc0fc84ff00fc3fc0fcf00000000004821111100044500092492a492bffffffffffd557480e38e779e72279cccccdab332daf
  | 2, 14 => 0xfe4ffedb6bffffffffffffff48f000b7edb6b6dadffffffd55748f03f0036dbfb6d60000ffc000ff0249fd7f27ce3e0f0f0e33c3ce3f900b7c92404929ffff00155700f000002492b24840000ffc000480ffffffffffffdeffeefffffaffffffffdb6d4b7deeeee483bbafff
  | 2, 15 => 0xe38e338e32279cccccdab332daa492257ffc0fc84ff00fc3fc0fcf2494812014ffe45550483d7ceb0ffffbbefbfb7deeeeefffbbaffa0000000000012900550000170006d9fd7fe7cefe4fff0fb3ffcfbf92402800030012000a00c000000ffffffffff9252aaaab7eaa8b7f
  | 3, 0 => 0xff8fff9e726fbdffffdabfffdaf6dbfffffff0000aaaab7eaa8b7ffc0ffc92404929ffff003fff00f000000000000000000000000000e38e338e3227bdccdddab337daafff6d7ffd4b7deee44fc3bbafff6db6d7ffd4fc84ff00fc3fe8fff492255b6c000000000002a80b4f
  | 3, 1 => 0x492257ffc0fc84ff00fc3fc0fcf9240000000b7de4444481112480ffaffffff2ffbdfffffebffffef000b7edb6b0000aaaab7c00000f03f0036dbfb6d60000ffc000ff0fffffffffff3f2fafaf7febcf7fdb603c06c3001b000f00c28314349201406c00c0d05050803c31c3
  | 3, 2 => 0xe3be33aeb6279cccccdab332ffab6dfebf93fdb7bffffb7fd7fa3c92000000006fbd5555481557480fc9ffc92544929ffff003fff03fdb0b7f9e626fbdffffdabfd7d8fdb6b7fffebffffffffffffd7fcfb6dfc3f03cf3f2f0f0e33c3ce3cfe4ffc9240db7bffff003fff00f
  | 3, 3 => 0xfdbffffffcffedffffff3ffffff000000000000000000000000000ffffffffff9252aaaab7eaa8b7f000b7edb6b0000aaaab7c00000f92492a492bffffffffffd55748000000000006dad555548155748000025492400000000000000000fdb6257ffc0ffffff55fc3fd7fcf
  | 3, 4 => 0xfc0ffc92406dadffff483fff48ffff4812494fed65500483fe8ff0ff6fffffebfffffffffffffffcffd2fffffc0d929ffffb43fffb4ffe44800000ffff5555483fff480fc0ffedb6b4929ffffb7ffff00f924928002b037b00ff03c01700002d000003f0252000003c000030
  | 3, 5 => 0xfdbffdb6d44929ffff003fffb7ffffffffffffed6ffaaffffe8fffb6d4800014037b005500003f030b6dda8003f025200aa03c028030000002492b00000000b7c000000fff4836d94ffffff55fc3fffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 6 => 0xffffffffd4fffffffffc3fffffffd2fffffc09000aaaab42aa8b4fdb692b6dabffffffffffffd7fc0fffffffffffffffffffffffffff01b001249400000000000000b709240024900ffffff55fc1557480fd24812480fdad5555483ffffc0fedffffb7fffffffffffffffebf
  | 3, 7 => 0xffffffffffffffffffffffffffffffffffffffed6ffaaffffe8fff9249280000ffffffff481557480fffffffffffffffffffffffffffffffffffffffffffffffffffffffe4ffc9240ffffffff483fff48f000000000024840000480000480924000000092520000000000000
  | 3, 8 => 0xfff6d7ffd4ffffff55fc3fffffffffffffffffffffffffffffffffdb6b7fffebffffffffffffd7fcffffffffffffffffffffffffffffdb6257ffc0ffffff55fc3fd7fcffff6d7ffd49252aa00b42aa8b7fdb60012480ffff5555483fd7fc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 455 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 455 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 455 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 455 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | 6 => 169
  | 7 => 1058
  | 8 => 660
  | 9 => 37
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x742abda0504096a31043e3e3
  | 6, 0 => 0x57f368ff57e91b0f5792a59856e38e9556bd98f556897624565565fa55972cd15322f3474e3f4ede4cfe34a34cf198b4495494fa459224d7457e6c8c44cefc90447d26644458a08640f7fddb3f9ec2e43dad71da3d2ad4bf3add6534399e4cee37c30aa6357ed6e135119c7a3502832d33d6c24230694a8a2ff112752f6f08802ea6f0142e26e0c6297fb650292d8375284c12b325a086ef259638ff2490ac8523d0c4a523415dc71c3b7554188d586618191a9917147708154817b414d380b114b178430ecdf4140dec91560c7beff90c3e09770bfb557209f6570c08e67ca2083bae3406285ff705b6353104fa3bc404d249d002f7ac9702c7bd4c02afa11d
  | 6, 1 => 0xc2faf9d7c1bebd9cc192c7a9c1813e13c16fc4a6ba3e9c41b780cb3fb6313a13b4f43241b4286c0daea0a298adc2726dad56a50dabd13238a67553c0a5657956a5297a3fa05a13529ecdd7ca9da5a1ca9cb5ef6e9ba615049b8d484a97ef8ab297ec637e97b88b9596cda99a94105b51930080e791c22ecf90afb8a68f9fde3c88c41c4b87f601138575d5578558a9d98504b51c83846dee817311e67fab7d917c0e5bb279e8b88479c5099c78a0e3fa7555acf575548abc74e9776774167a01720702d1711f757f711539bd70037b9a6f5f39806dbed2d46c5e46686a9b3ad267a77c5966f939b065d56c17632470f960a4aaf35d5d07bb5bd298605a3f4e27
  | 6, 2 => 0xffa21024fec072e2fe6ae497fddeb004fd46d31cfc5e6085fa1040bff9fb67f1f8f88370f66aca8ef5fa0bddf4f0e501f4e1350af3d42023eeaa3d54ed6113afeccf2eb5eb450315eaa342adea3528abe705713ae6a28b07e44672fae3e5d85de3cb16e4dc800667dc3ec294db32b517d8f9859ed81c67d9d1f04f38d1bee18fcf534799cc6d90d2cc56b154ca0b6da5c8541d43c7870dcfc60e03a9c4392063c39a65c6
  | 7, 0 => 0xe860f5f0e56e7f80dffa8a60df55ab60d69f8b30d1898a10cefce3c0ca0f5270c51f0e90c5044100c4aed7e0c451f2e0c33e2950c1a8ae60beae6200bb16cc90b6823d50b4e86960ae507220a91bd830a5779500a35e04f09ff173d09ab03ee0975d7d209451ef7090c7bee0909518d08ff05a50891d3ec0877477e07c0ec4507a8ba9d076ca8b5073180ef073101d6072b8fbc070298d906d0221406931115067b72fa05f64e7405d48fe505936841058821c3056c0a580538722e0536ccb804f27c6e0469870f039d8bc8034829b80313334202d6b59702af43b60285c8da01d9bbc60139acb001337034010131ed00e3454100babb9b00a163ec0003bc4d
  | 7, 1 => 0x1c1b4f211bf30c731bc4a2331bad57cd1b80cfc91b7e11681b5f839e1b5a390f1b37b0251b1e071b1ad7126d1aa030a61a27e8a81931313f191b9f8b19011df918fa93691874ded0181c0ca3180bc52117f731ec17d3ca00179f56e0177f261c17219a4d16ff47ca166030cc163e723d163044fe157ca56d1513d52b14dc0db014a271321479277d143cdd4213db80c413b00445137d159a136dfdc71360813613070f6812f79db51268610c1250a6cc12344f22122b43041218da5a120d0f3e11ded80711bc74d3118e29a21184775f1101aadf10e7060f1090d4931079e5791041e4e60ffd77280fe849b20fd0eae90f951dac0f7aad520f69f3ba0f59536d
  | 7, 2 => 0x2d3c4e342d23749a2cf1b2a32cdd6e902cccdd222cbc75032c76e7bc2c46766c2b986fc92b87e9732b5f5dba2b2ee6b12ad0f0352aba6c822a6230c029ffda8d29ea602029e0b7ed29d8b8d12958074c28fb3b4428e7344628c575b7287f38ec27e6dd3527d81af0278b7ca52773b8db277030e427658a05274327e326c7b764268b58172636069326041914260300c025b09a14259602d1255ab8c624a7126b24510b1c23c3d3e6236221852346bf0422d4f880225044ab21f97daf21e0260021b89a8620ae55402095c482208cfc252069a9e6205b4efb2014f6c61fefd0381f0aba111e7de7211e2e27a11e2de9f01de2f30b1d8ba0af1caf01861c669ad5
  | 7, 3 => 0x3a12801f399a680e398866643975eaa03966a7d5395d73d23926d0fb39170b0e39170136390d6cb5390a1faa3878e26b37ccf382377e35a037235dc3370c12e636f77f6136e9b4de36bd191836a54b323668a4b13652973f362f45003610934135d2ac5935c8ed59359441ce3548f0c935179ab534f5a8ff34ee810e34bbbf6b34a4bb4b346fc1b133f4f10c33a2557d3397d085338cd1a7338ca333336456b53347b6d5328d461d32607e9c3229cf8a320be6e331b8a78d3164e7e830ea050630c1874830be6335309e59c230166e86300dcf042fc206492f996bda2f45eb3b2f3605002ee99cf62ea2529b2e51cea52e36f3962e1821642dc2b55f2da93860
  | 7, 4 => 0x4b4b224f4b01ae4b4af7ca634ae3cbe74ad8304c4ad4bf8d4ab3b23d4a80849f4a77870c4a1e2fb0496e2537494dc8ea493fe198491384b748fb6fdc47ef5231471f10cd470a627b4663f4dc46250cd24612e8ec45b5c21a45b3923b459003fa4567e38b453b51c8449028304434ab2043c02be14303b9b342b7951a428814b9425cbab8424e80b141f812fb41795f66415ec5b0412b806d4088dc5340777f623fd7371e3f8887513f61959f3f4384b93f0ca2f23f0028873ed3e4373ea0d5ee3e9e3d9f3e8a9b433e0eeced3d6d90453d5acb853d3953f53d18ce7a3cc63f523c8ef79c3c5936f63c3132a73c08f4103b8dcaae3b8214fe3ad32eb03a14a5ed
  | 7, 5 => 0x5d448e255c8581a55c75eba05c6f7e7f5c6f06355beaa7ec5bd7019d5bcef71f5b3fd6e45b0be0bd5ae63bb05a3f1ea558ff5b2158d2fcee587d3034581dde9757d6bebd57896fd05760a7835758950457105f8756b3e7e05688b65756650c995627727b55d15a345578dbed54c5c3a1547a415053f4d42853ba0d83538e8c5d53560f42528bda6c52569880521ba0685215aaac5127d96850ffbcde50216f3b50163bdf4ff47d504fbbe0534f9b58fd4f6f3c6c4f6d14b64f3b85ba4f29e0d14eff78564eeebebe4ee0a3f94eb01f0b4e50438c4deb8f024dd2f6ac4dab52544d9b1f0e4d9065bf4d3320ad4cbd1a7b4c9b77ea4c8a0abe4c350c634bf7bf07
  | 7, 6 => 0x6cd6c8606c79d2d16c73f33e6c5f0b096bc734426ba68ec36ba0e55a6ac5e3956a7398016a5d6d8d6a2a681b6a09992e69fc764669944ca7690315826889e0736810f87c67ba188f679e92206770f194675ce0b8675cdf69674db09066e2dce066c92d0466c3e85266afd55566ad9f40665459e065cee4de65a071736599a71c655ca04e653df48664e4a61b646f49c663e0daa363da69666368653462fe977f62d1bbfe62ccf2c461c90b8661b55607617c7006614187b8612176f4610e0eaf60ec502060da198d60c74965602730d05fee74ea5fc444005fc39fa05ec06aa95e81e0665e5e39bd5e2af37d5e240f755e1f4b115e0501665dbf7c615db4ed4b
  | 7, 7 => 0x7c4de4f57bf5e21c7bc7bc8f7b2246947b205a2c7afef4557ac8128e7a8b82d67a804b167a68497c79739b367928ffe178d5104f789757187856e101785591a878276393776d562d77475998768856e2768812b4767f722f767c4a657662a497763e52c07635c75675b4100475a999bc7595d43f756f97c57567283f7543d600753cd87c7522dad374ae44da74262cd673fad5ba736e5d067355090273405c5672fb49e772395a887208d991719afeef718fe5f4717cb6c070f0696570b89b5770abd6ca708d871c708c04e070509656703e3a6a6fb240566f4ed3d16eabb4126e3969a16e356e346e295eb96e0f47026df22b9e6d25bd346d1c5fc06ce79336
  | 7, 8 => 0x8e5016ba8e3dd48c8d9f7cfb8d93fd858d32f1478cf93e198cafb00e8c41e57f8b33a4318abe55c88a6c67b38a4cadd08a3432228a206f6189b4ce2489a81592898c180c8985c13e89736377896c9c9e894eb3d189253d298907695388da08938896af0c8882b6378858d341882df267879cb8be87741d35874670d286b339ff8654e1e8864015d18597b3f0857a9b80857885dc8561294c8550838c8530b54b84dd550f84a63bd9842f35f48422344c8418d0d18395fa1283085bea8303c5de82ee4774828bbd5d81d34bb581b3e3d88140228c812d36fe80b06233809a22398017ad4c7fa386e27f34ac6f7f16c98d7e36f1407deab6337d1328b57cf9946c
  | 7, 9 => 0x9c5450049c05d7fc9b956f4a9b69b2ca9b3747c49aff38ec9add7a5d9a9081629a383f6a99eba47299d39a8b99b0484c999572f6998e81dc996a544a995c160d98ede31198d1cf549871d748983e43a2981c1dba97be88cd97bb0c799791c134975b89c19757991a9737e8a19705bda6965f42d89638752995fa8e419539aad994d7cd75940b350f93f0f74c93da54a193d1fa3b93ca376593646bf0928f3749926ace639267466c91bbdcff91a1690991a06b6c918cc9d091519451913e8f9f9126458f9117501e9110daea90c20f4b90a7af9c9085ce4d9035b0ec903084ac8faa386b8f4736618f212ce38f0d1f5a8eec82708ee289038ec322f78e8554b7
  | 7, 10 => 0xabcaee65ab739c09ab064891aafa63baaad8b033aabb13fbaa7b3ef3aa5056b2a9e4f828a9e05fcaa9979555a9430d46a8b2df49a830697da7df69cca7504c7ea70ff54ba6f0698da6d67604a6778070a62bfb76a61825faa5df2d46a5b7e5e2a596f8baa56db6dba544fc09a5131d6fa4dc1970a4ca2b77a454e127a3e997eaa3120dc9a2d4b0bba2d128c4a2c013dda2849ca0a2836283a2754b28a23591f7a20951b7a14e09a6a0ba5741a0a291f7a045b5dfa00a0aa49fe06cda9fdbda659f73db939f25729f9ee8402f9ee33ce79e57715f9e5494c79e522e459db3b86e9d693aad9d4cdf899d39b84f9d35d5f69d2c109c9d1992669cc97e4b9cb6c415
  | 7, 11 => 0xba4cdd92b9c482a4b99d2edcb98de3f4b9113bbdb9012b50b8d73c9cb8adcae5b89f86c5b89c9b0fb89a4bd5b87a7b33b846c6edb82f4b4cb81bab46b7c8b347b7b151b8b7abe818b78e6097b777c4cfb6aefbcdb690892eb6223002b60cddb8b5cf45d4b57b861fb55bb435b5582c3eb50de9bfb4ccb289b4c8a104b4418de9b3c3bd06b358ba44b34acaf8b2df2d80b2bc8906b2ab3aa7b1c24a7fb15b0a64b12eba5eb11c225ab0b64245b061e6a8b03e1dc7b03d9177b026f193b01a02feafc067caafa095e0af5fa4cfaf52cb6aaf30d320ae500f21adf88a58adac159dad8ac0eaacef2883ac9d4b7eac2a84c5ac1622fbac124d99abfe9dd5abf99103
  | 7, 12 => 0xc8a0bafdc800b15fc78493fdc77d6521c6e1bd74c6db6c58c6c25750c67ed741c65511a7c639282cc6380503c5fce653c5f95e5cc5baed76c56630fac53960b9c53386e3c48290e4c4484cb1c439c78cc33fde0ec2d8d9ffc26c7280c1ef4465c1a029c6c19d0f9bc18604b2c1816788c17a63ddc135f097c11c134cc0aad342c0684832c057779fc041c7fec03691f8c02e5159bfc356fabf9eb5febf5169aebf4c849dbf332672be86551cbe47eddbbdd6c696bdd4fd07bdbd99c6bd816734bd767ab2bd67066dbd57b953bd5007a4bcb9d0f1bcaeb2babbfe3380bb8b5491bb69eeebbb4add57bb25247fbb1884c3bace1b3bba83bf59ba6651f4ba4f1eab
  | 7, 13 => 0xd8b3a6c1d8083958d7d3b0e6d7c9d0fdd7a28d68d74b9fccd7244ef1d6cf9d79d682427ad654ba97d6076318d58f0a27d58069dad57f5945d523d85ed4a2126fd46a1c4fd44bf036d42cda16d4279a42d40d082cd3bf3db6d34f0269d33c15ccd2ca58bcd227c0c0d202a09cd1d9f268d1b7081dd1a4b4c8d11194d4d0f51a75d0ddf4f4d008803ecfe00e55cfcce651cfba7bf0ce30afc8ce229952ce2061b1cded8847cdd59e19cdb1a3c1cd3d5fe9cd24bdf9ccf54431cca9240dcc61c1bbcc493475cc478247cb9fec7acb82671bcb56767fcb214f4fcb1e4658cae30c34ca78034cca413250c9e68fbfc9bb2ccdc978ac29c952a32ec91b24fdc8a5adde
  | 7, 14 => 0xeaa59ab9e9d2a346e9615dc4e9000c28e8b96856e89776d5e835be74e7e1bd1ee7c77049e776c717e744fa7de6e9c486e65905a8e5eb0704e592816be53cb0e6e5000de2e4c54533e4ae3a4ae49709d2e485ba91e42b15fce3f43fd6e30f56ece2d72b5fe2a40986e24d3f82e243d4c0e2269ec9e20e9720e20967a4e0f8803fdf5e8ecfdedfcd84de8d753ade770fafde6f68a2de096a95ddf25f6fdd5737c6dc8abbcedc773f0edc4e494fdc475d5cdc2439d2dc185a64dbd56cfbdbc2816ddb8b9fa6db8828b0db57c61adb33a2eadb2d4183db20e8b1db126aabdafe5c63dade628fdac79d07da0f70dcd9ec8cf9d9653f2fd9351350d8cf0c46d8c02ba6
  | 7, 15 => 0xf84907b6f83767dff7c4f1aef7aedcd5f77f7b02f77d9447f766e720f7361cbcf6be407ff6be1b59f62ab9b9f5ef30d3f5c085b6f5a8419df55daa45f55cc17ef4cad83af4959a9af48dc47df47d0dc4f473714bf350c8c7f312f003f2c866d9f25056e8f1e4bf45f174372bf14bf770f0f93e04f0b3f493f06f9b64f042d506efd50bf6efc2e8cbef20aaeeeeaa9cb3ee9f484bee94a760ee6744aaee5db8d9ee5c41c7ee4424d3ee0f2c2aeda63b9ded853575ed828e9eed7f06a7ed6113afed3c9defecf442cdecde33eaec95637bec953893ec48cf8fec1a55b1ec0c0acfebbf6fd7eba62559eb8d1f50eb7fe106eb5b6847eb0ec2d4eab87239eaa74662
  | 7, 16 => 0xffa51c9eff6babe3fed634b2feb05e48fe9edf05fe9888c1fdf39789fde618fefdacc1effd8d0b63fd41744efccf5712fbccd2cafba17b77fb70e3a1fb531aaefb48ea22fb3c0fc5fb3647f0fb28c0b0fb05b458faf72a31fa86c0f2fa82cad5fa73d564f9fde3c6f9923632f988a1b1f906bdb1f905cab7f8b10098f8aa079bf85763bff855dbd0
  | 8, 0 => 0x1ab0bdc01a512f1a19056fde18d249fc182316f117d0b1b81795e897165c071914d8760713e066d31398ef5013741cbf13172ba712afea60127e08431203cd3d12034bf411aa665d11984aaf1134d98b10fb98ac100673930f5b4b4d0f3fa5900f3ad1d20f0eb80d0e0815b50ddbe2190d82bce40ce9471e0c96cc030c773f860c5d09e50c578abe0c0d30c80bfe0a830b907baf0adca4e30ab35a530a7b81a90a6e173a0a1fa6d6092d7b59089092cb07db97c8074f5184072f7f9a072b442106e1b524069910f8068a022605dedabf04d9263804c0635403c5ab72030285c302364b0c021425eb0207384501dbcf08012c9525011ae94c00ddf2a30028e6e6
  | 8, 1 => 0x340a2dc333fa8a6f33dd330932624d2e321af59831cd2cc2316461b0315793512ee480802ecb0af82e8161812e5e87332e5ad0f42da938602d9c2f0a2d964cd22d8fa4172d3767d92b7606152b6edaf12b6276682b1250252adb030f2a709c1529cf964b29c14690298a64c9294fefd22946da27292cd5a028e43b1e28d33cda277001772629e4ba25b8ea7e254a64ef25050bbd24b7414724adcced2406283b23d66c0123d4433c23771c9923511c7e22e5603921b11340216a7a5e209f67772073dbac20413c611f6c42e51f598dcd1f233dd11e7a9e281e6e8b4f1dedaf2f1d6cc1251cf51ab41c726da01c4f9d401c0e35fb1bfa5e071b5837d81b1e971e
  | 8, 2 => 0x4b8bd0864b1a6c944ad6c4c94982a83a48f2133348729a8747fe851e47aa8650479eb2bf4729fcca4719203d46a00c7e466ec9ef462a81b7460f732745db1672455186bb44cc331244bce07c44a1f9124424224d43007ac44210a9cf416b83fa40fbaa51404f1c0b403b100f3ff68f7c3f565a033f22939f3ef803273ed3e4373eb9d19d3e95daab3dd3d1193db6d5af3d79f0be3d4653de3d421e443d4090303cecc7523ceb48163c82caf53c1a0eb13bef7fd43b860e3b3b7a38d33a93fdb63a639c7939def1f939b588833918c5e237839df3375cae6737480a6e3740a3f8367490733665029135a63ddb35758c3a351f28e73517af45346eef693415ef49
  | 8, 3 => 0x616e6cfb615cecf9611f4c956105d48b60e2837260de9ed760c7cc875faa0f485f9c88fb5f42f66a5f0070025ec4e5225e76f40d5df356535d9313835d85382e5d2be6265d2251fb5ccd19515c99a7b05c09abb45b9300ff5b642e405ab1743c5aa362225a659f515a3189ca5843cc14583fe4dd57f54dac5759a0dd5709eed656f6dacc5682191155b0691a55802c5955432b30551bf51d54b2751154acda40547a381d53af9a6d536d36bc52d9dbb352c743405288adbf528778155259d3f65214412e520cb61851e8ca485169f3c25146eedb4ff6b4164f47666b4f402cf04f3dc68f4f23b3f54d654bd94d60ad1d4d1f0d0a4d0926484c3413564beff093
  | 8, 4 => 0x79925e6379478440789c2ad6775fe21d7703944876f5200b76ccd572769239d875a33844757c98e975799391751a8a697433b9e7742490e173f2d574739aba4d733f0d8f7265fc27724be98d723112c2722f1a60722baf25709007b36ff842d26fe334a96fdeeb236f18262b6ecdba586e9f6f316e6019a66def1a866ddf9bf86d097f346ce1db266caaddd26c6fb5386c53776b6c3fb0cc6c3b3fd86bd100ab6aef6af06ad2bbe86aad1ab569df908669a020e96990f250689a8b93687be4eb686b79bd67c38335670c27f966a83bea668492776673a3f36589e6d0650d018564fe0ced64e8453c63e0daa36388f31c62e4a82461ef8f4561c4ca0961aab76f
  | 8, 5 => 0x8af104c38aebb8cd8abc432d8a59084f8a2c30a98a1e349e891d8b7388f3d1a288d9bf08887fc31787eccaff879cb8be878f7c00869920c38679d8ee867886b0863e8dca862c0e7885f394f385a5fba6855fe1768538221a84c7ef06848e7339845f52cd84515c62842e0a2383a7510f834f78638338b34d8326c83f82d244e082bdd06b82912c5381609163813494a080f8674380bf2f2980761e007fd0a08c7fc58d287fb76cb07f3218677e64327c7e439ce07e29b6107e1a41d17e1902957cd1c3137cc8d37b7cc55b347c35fc257be224367b34b1e67b0410d47a915ed17a73dcc57a5260d57a4a86af7a32246e79fcbc3979eed83c79eac4a479e8677d
  | 8, 6 => 0xa854886da7b6a8d1a7b45779a7a52599a787170ba7325707a6c36e48a69ea38aa641cd3da46d1040a4219285a3bc95ada1f93924a1b7ccb9a1798e48a0996627a08a9f8f9f7083209f665d639ed6f20d9ea809f79e6b37349ddc40279d99e6009d4346a79d1eedb49c2db8489c0081ff9b2729919abbdf9e99f3538199eba47299e605dd99d191d899601a5b98a02c33988a940b9856c76d980b9786971d1063971b0b0c971576b3969dce7696598bf095dafd7595a5e40295244d06943c37c09430861d92b76c1d9292db5692586433924c0e4492251e76916cbbed9117501e90bff9e9904481bd8f0d1f5a8e8a72468d6196138cac0e998bf9ac1f8b313f37
  | 8, 7 => 0xc401c7bcc3c94e1ec3b2d527c397ce49c28895cfc1c961a3c1a17268c0b1d38bbffa6377beaa9bedbea0b357be46a967be447e4cbd0b56b6bc99bf6dbc61b383bc493651bbfe3380bbe65413bb73ec4ebaf6b536bac7e909ba193071b9b6b765b94a71c2b917cd8fb91526ddb89cf869b883a0bab873dd03b6b9fdb8b6b87180b5f3d32ab5ae34cbb5295263b4005fd8b38388a0b36f1e86b359fd8cb30751c1b2c3d893b2716118b0def860afe6373aaf18598aaec60e88ae42d19aade478c5adb40031ada8e087ada2c284acd12ef0ac905a35ac857047ac03c689abb3b26eab8d39dcab8343f3aaab0016aa57ed2ba9dcb0daa9aa8a22a8adeb37a87d0737
  | 8, 8 => 0xdffc3c88dff6d8e6dfdc66f4df632782dd4e61d9dd2676c2dd076f96dcdb46dbdcae7700dc400327dba8f6f6db2bf2bcdb22e5a3da40aaa2da3e4308da3bba91d9ce1a0cd980a4dad9572f2ed8a058a1d85ec19bd76b586dd74a8cf3d744e4e4d7202886d56e1b5dd56a2110d553ab03d513ef94d4e71ac7d45b9bcfd4029aa7d3dcceafd3c2bc15d2cc32a8d220727dd12c9509d0a04b2cd08ef8b3cf3c511ccf2bfc21cee4c0d7ce21b05acde7a1accd75390eccf611f9ccd2bfbaccaea0ebcc498e70cb9ed109cb0bf4d2caea6e3dcaada87dca6f605dc9eba3e0c9dc7472c88e04d1c85c2247c7b2b977c6961c3bc665ab70c5d12534c5abd254c4724e40
  | 8, 9 => 0xf6b1a46cf6775773f65a6128f4ea3e47f4e5aef1f4d53b27f4a87c20f498f3c6f4985f28f4586805f2cdd8a2f28e22a6f1714c2bf1551f9cf110d2ecf0fd7c3cf0fa02bdf0f93e04f0cb414af0af7675f09d6ea6efced22eefbf048eef463ff4ef20aaeeed4cb68cec628b55ec49cb77ec353e28ec02065ceb9a0147eb94363ceb6e52dfeb693e5beb387d72e9c11186e98d012ee955a311e92f5526e92179cde90c618ae7b46f4be7919837e65117a9e646e807e605e7c2e5df0074e5b9d19ce5b3348ae4f1973be48b24f7e4491768e43e99c8e3609535e2b31bb3e28d7487e2699555e1b418c1e19a597ce11b01c6e079795be052c65fe02ff8c6e0119ff1
  | 8, 10 => 0xff4ee851ff1600c5fea82cddfe02d276fdae81a5fcfd74c7fc481500fbd7cab9fb8c9ad2fb7f6cb6fa8ae9a3fa7fc083fa3b72c5fa0434e2f98187cef891dd94f7e6f7f4f7965a78f76ac41ff6ba45b7
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7ddcd7784dac79d07d292fa8ecd087d4bcbc2a3a1c56e85b2c439c78cbe137c31b398956eb2f317faaa179779a31aba40a11191f49222e77090a7af9c85e9baae7b9511f56aa6156163e0daa35c4f4d0e586cdc5d4328eb013f2081f13dd5d1c13d421e44343d60ba31caa44b2efa42272eaf124025b09a1415d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xdc6204131500310ea30282a00621cc60505400
  | 6, 0 => 0x3a8c2a02600000000000000400001b0a09018000000000001000008c02a4060037181254c0800001b00a901800dc264153020000000000002000000000001000ea302829800005c05416302003a8c2a0260000000000000040000000000008000036015203000004c02a4060007858054c0800000322a1000001e16015302000aa2c02a604000000000000400090b00a9810005c05412302000008c12a4000071181254c0800868b00a981001881050530000398c2a026000075181414c00002e02a05181000dc60495302
  | 6, 1 => 0x238c092a604000011805480c0000000000008011c26415302000000b0a8400000000000000400c0b10829800000000000001001b8c092a60400000d821480c00000000000080000000000010000000000002007158c404c0000090b00a981001d461501300000002c02a404000009805480c00000142a100001d461501300000000000000400720c5310c080000310a090180000000000010022a2c02a604000010115080000001b0429018011c60495302000b80c8246040017019048c0800e23024a981001cc61501300
  | 6, 2 => 0x20000000000004008e3024a981000001601520200000000000020005858054c0800e630a809800000000000001000242c02a6040000000000004000f0b00a9810001216015302000008c02a4040037181254c0800628b00a9810000000000001000002c0244000071181254c080000000000008000061081202001a82c02a6040017015028c08000000000000800951601530200000000000040017019048c08000000000000000000000000100000000000020003858054c080000230a09018000000000001
  | 6, 3 => 0x398c0a0a6000017019048c0800e23024a981000dc60495302003a8c2a026000000012150800002e03209181000000000000100398c2a026000062041314c00002c1b00a9810000000000001000b80a9aa6040037458054c08000b0b00a9810005c05416302000002c02440000160d9054c08002e0320918100000000000010003c2c02a6040007858054c08000001c2a100000006214120300188c418a6040037181254c0800000322a100001c460495302003884c82a6040073119104c00002e02a051810005c0540a302
  | 6, 4 => 0x2000005805480800ea30a809800005c0641230200238c092a6040073185404c00000000000000800dc104c53000001c2c02a6040017019048c08002c01c0a9810001216015302001922c02a604000011805480c00001300a901800546510130000000000000020073181414c00002c2320a981000582641530200398c2a026000017019048c0800ea232209800000000000001000006c2824060000055150800008e3024a9810000e16015302000b22c02a60400000000000000000000000008000021408203
  | 6, 5 => 0x1cc61501300000008c28240600000d805480c00001300a9018005c06412302000004c02a406000009805480c0000000000008000000000004
  | 7, 0 => 0xca20240000001844548000000000000008000000000000000002c81c400000000000000800001320a9010000042412200000000b014400000000604880800001326a10100000018c920200000ca882400000018432480000003188a9000000016514200000000000000000000000000000000000000010000003816200000008aa28404000000002840c0000014829000000000000002000008a814404000000a3108000000032071000000046015203000002a8a840400000124048000000208809000000043041200
  | 7, 1 => 0x6c08240000000d804880800003024a90100000000151030000000000002000005404880000001320a9010000000000001000000302c400000001903880800000322a10000000350d52020000009014400000010402880000000000000100000038122020000040824404000000e324808000000000001000004350c2000000086824400000000e01880800003020b10000000365142020000000000002000000a4048000000302829000000046415202000006a1aa400000000003840c00000326a1010000000000001
  | 7, 2 => 0xc422a400000001532480800000344090100000460d5200000000000000000001154508000000318809000000001815202000000b082400000000000000000000000000000000018152020000000000000000001903880000003280910100000038062000000000282206000000005440c0000000000008000015454200000000b02440000000c5310800000018a6210100000415012000000000000002000000005840800000826290000000000000000000009014404000000021440c00000b00a90100000000c4102
  | 7, 3 => 0x7024400000000a41480000000b28a100000000645420200000c082c40000001941048000000034809000000063105202000000000000000000d9450808000001c031000000021406200000002c02a4040000000000004000001c0a901000000000a103000000000000200000164148000000000050800000003815202000000c80c4040000055104800000022a0b1010000000000002000008c1aa4040000016310800000000c0910000000264d420000000c622a400000000002040c000022a809000000005412202
  | 7, 4 => 0x31924000000184454800000022a8a101000000000000100000000000040000184354808000002c09101000004340620200000000000060000000000000000000000000000000388120200000000000060000181414800000002c09100000004101620000000030144040000115450808000000000000800004540a2000000020814400000000e21480000000000b0818000006406202000000b202400000000000000800000340a9010000061501200000002c02a404000000620480800001a86a9000000000000002
  | 7, 5 => 0x400000000000040000308649000000000000001000002098a4000000059450800000018a6210000000038c9200000000000000200000d9450800000003203101000001540620200000ca20240000000d8054808000021a07101000003241220200000000000000000019048808000000000001000003604120000000c482c400000000604880800001326a1010000000000002000000002a206000009935080800002306a900000000380a20200000c21aa40400000000000000000000090818000000114100
  | 7, 6 => 0x70824000000184204808000000000000800000000a103000002c02a404000010d054808000000000001800000380620200000000000000000000000004000000000001000000000000000000ca0824000000016414800000001c031000000003855202000000002c206000000e048800000002a051010000000000002000000302c400000000015040000002088290100000000c8103000006a1aa4040000006104800000001c091010000000000000000004ca2840400000000000040000000000000000000006102
  | 7, 7 => 0x8c1aa4040000000000000000000c09100000003500a202000004c9a8400000000003840c00000000000000000610d5200000000b202400000018540480000000aa2a100000000640e200000000a8244040000006058808000000000000800000000000100000208144000000000000000000002a09101000004551420000000000000040000115058800000002c20900000000000000100000031aa400000000e05880000000000a88180000204d4202000000000000000001810588000000000090800000061501200
  | 7, 8 => 0x700c4000000109104800000010209101000000000000200000ca202400000000000000000003080b1000000006514202000006a1aa400000010c404800000022a8a10000000038122000000042824400000000a3148080000000070810000026514200000000c8a8404000008104880800001b28a10100000000121030000000218204000000e05880800000b00a9010000002901200000000a80c40400000d8204808000000000000800001601520200000071aa40000001812548080000102629010000015415202
  | 7, 9 => 0x7014400000010c02880000001920910000000615012000000062988404000000002840000002306a900000000000e100000000b12a404000000000000c00001020b101000004350c20200000c2192400000010d048808000031a80900000001040a2000000000000004000018c404800000002a0b101000000480a2020000086882400000000040040c000030a80900000000180a20000000000000020000000000008000002c051000000006514200000000000000400001941048000000024051010000000015103
  | 7, 10 => 0x9082400000001640480000003288090000000018412000000003024404000009945080800000b2091000000063115202000000302440000000993508000000000000008000015412202000002c02a404000010131480000001a80b1010000000000002000000020a20600000580548080000034809000000036514200000000c80c404000000000000c00003188a9000000036015202000000b0144040000181430800000022a8a1000000005841200000006c02a40400000d81048000000000000008000036514200
  | 7, 11 => 0x720a400000005515080000000000000100000620c5202000000722a404000001604880800000000000100000038c42000000000010206000009935080800000146290000000048d52000000000000000000001901880800000240b101000006041620000000070824000000006414800000030840901000001550120000000c41aa400000011501880800000b00a90100000350d5200000000000c200000000e04880000000b00a90100000058c5202000000b02440000000000000000000000000018000046015202
  | 7, 12 => 0x600000d945080000000000708180000018122020000000000000000000e40480000000328a1010000000085103000002a814400000000000000000001328a1000000006412202000006a1aa404000011835480000003020b1000000001812200000004c9a8400000018505880000002180b100000006111520200000052024000000000000000000010a829000000000000001000000d082400000000030040c000022a8a100000000640e20200000032024000000016028800000021a861010000005841200
  | 7, 13 => 0x1a1048000000000000008000020416202000000000000200000d810480000003028210000000000541000000000000004000000003840c000001c091010000026412202000000901440000000d90488080000312809000000000000000000000002420000001190388000000000000008000000000002000000ca2840000000d435480000000b00a90100000610c920200000070244000000118204808000001c821000000016514202000000000000600000000000000000000000008000045415202
  | 7, 14 => 0x6000000000000c00000aa2a100000001601220000000000000020000019350808000002a0910100000204d5202000002a8a84040000118354800000003480900000000000000100000c622a4040000000000000000031082900000006050c200000000b18a400000018c058800000002c051010000000000001000000002c20600000d810480000000b28a100000006041620000000000000020000000000004000021a861000000000015103000000000000200000000000080000000000008000065412202
  | 7, 15 => 0x700c40400000124148000000000000018000003915200000008a824404000000e104800000010a209000000063101200000000918840000000190488080000000000008000000085103000000c9a8404000005505880000001328a10000000620c52000000000000002000000a3548080000032071010000003905200000000908240000001180548080000014809000000000000001000000002c20000000d9450800000002c80900000000640e200000006c00c4040000118054808000022a031000000001841200
  | 7, 16 => 0xd10240400000d8104800000021a809000000000000003000000302a4040000104048800000000007081000001601520200000c082c400000001904880800000000908100000000000000000000000004000000004840c00000b00a9010000060504200000000c80c4040000012404800000021280900000000684120000000030144040000016028800000021a86101000000000000300000c092a4040000181058800000000000001000000000000200000000000020000019450800000000c409010000000000003
  | 7, 17 => 0x31a8404000000e20480800000002a0800000000100103000000b1aa4040000099104800000000c051010000005901200000000702a4040000000018400000000000000000000640e20000000c420a40000000000000080000230409010000000000000000000312a40400000000000080000308409010000000000000000004ca28400000001a0548080000302621000000016015202000000d202400000000620480800000a88090000000000000000000000000000000000a4048000000302861000000032441200
  | 7, 18 => 0xc824404000000e35080800003280310100000018c5202000002a014400000000021440c00000006408180000000000010000007014404000018435480800000000000080000000000010000003202400000000e104800000021a86100000000000000100000000000000000000048400000021a05100000006141620000000000000040000000000000000002c2090000000604c42000000000000000000000e25480800003086a90000000000161020000000000000000001945080000001300a901800006510d200
  | 7, 19 => 0x1c200000009805480c000002a0510100000000000010000082988400000000604880800001326a1010000041105202000000c81c4040000000038400000022a091000000004841200000000718a404000001a404800000000c0b100000004604120000000000000060000019038800000002a4a901000006050c200000008aa284040000194018800000002c0510000000018122020000007202400000000000000400001b0209000000001816202000000c9a8404000000000000400000826a9000000004905200
  | 7, 20 => 0x8482c400000000e02880000003086a90000000054c52020000007082400000000041440c000000c0b1010000046095200000000000000200000d4354808000001c091010000060416200000006c88240000000000000080000328829000000043006200000006a1aa404000000e05880000000000000000000654812020000000000002000018432480800003020b10000000631012000000000000000000000e048808000002c8090000000054d420200000000000040000006028800000000c209000000000000002
  | 7, 21 => 0x2c02a404000000620480800000340a90100000411052000000000000000000005805480800000000000100000460d5202000000a824404000018125480800000a80b1000000000000002000000b014400000000e058808000021a86100000003608120200000000000020000000000004000021a0b100000000541220200000c0a084000000104414800000003203101000001040a200000008601c4000000000000000000032a8090000000000c8103000000d082400000018c404800000000000000800006050c200
  | 7, 22 => 0x2c02a40400001813108000000000000000000001816200000006a024404000000000000800000006408180000054162020000007102404000001202880800000322a10100000064062020000009082400000005805480800001b28a1010000000000001000000318a4000000006028808000003207100000000000a103000002c02a404000000000000c00000244a9010000000000001000000c824404000008104880800000000708180000460d5202000000d02a4040000000038400000001c809000000000000001
  | 7, 23 => 0x42a024000000000000004000000000000000000000000000000ca81c4040000104414800000021a86100000000010510300000000000000000000048400000001c0b1000000016015202000000918a404000009805480c00003028610000000064122020000020a0a4000000055018800000000000001800000180a200000004c02a406000000000000400000000000100000049012000000062988404000000e314800000001c0510100000610d5202000000001c206000000050440c000000c809000000063101200
  | 7, 24 => 0xc80c4040000019038800000000c051000000000000000000000c82440400000d8054808000000000000000000008510300000c219240000000d8054808000002a051010000000095100000000b024400000000041440800000b00a9010000041105202000000a814404000000e154800000000000000800000000000100000c0a0840000001854308000000000090810000061115200000000d082400000009805480c00000002a0810000063115202000000002c206000000e40480000000b00a9010000000000001
  | 7, 25 => 0x2c02a4040000194414808000030a80900000000640e200000000b02440400000d904880000001300a90180000058c9202000000000000400000c5310800000019280900000000380a20000000c21aa4000000000058400000000c0b1010000063101200000000002c204000010d4308000000218091000000000000000000004ca28404000009805480c000020882900000000000a10300000000000040000019150800000002405100000000000000000000c082c400000001210480000000000000100000000c8103
  | 7, 26 => 0x20000055150808000010209101000004340a202000000b20240000000d905480800002088290000000000c01030000000190206000000000000800003028210000000018162000000000000004000005805480800000b00a901000000684120000000000242000000006354808000021a4090100000631152000000003202400000000e05880800003088a9010000046454200000000022820400000d8204808000030262100000003601520300000c2102404000000000000400000320710100000064d4202
  | 7, 27 => 0xc622a40400001810588000000232209000000000000000000002a10a4000000016048800000000000001000000180a20000000c682c4040000055028808000000c0b1000000045441200000000ca2840400000d54048000000328209000000020406202000006c10a404000001505880800000246290000000651012000000009014404000000004840c000000082881800000541620200000629884000000055204808000001c6a90100000610c920200000000000020000059450808000001c809000000010505200
  | 7, 28 => 0x4000000000000400000000908100000204162020000000000002000018c45480800000aa2a1010000016015202000000701440000000d8054808000000c80900000001601520200000c22024000000055048800000001c031010000003816200000004282c4000000184454800000000000001800000580a200000000a9aa40400000d821480c000000000000000000000000100000c098840000000000000000000082051000000000016103000000020a2060000012404800000000c0510100000314c4202
  | 7, 29 => 0xc81c4000000016048808000018a62100000006041620000000c222a4040000118054808000000000000000000390920000000030144000000016324800000001c031010000000000003000006c12a400000010d018800000021a0b1010000002901200000000302a404000001915080000000240510000000000000010000000024206000000001840000000000308100000000000020000000000002000001602880800000000000000000610c9200000008480c4000000059450800000001c8090000000028d5200
  | 7, 30 => 0xb0824000000012404800000000000001000006311520000000000000060000016018808000001c2a1000000000000000000002a8a8400000000000000400003088a901000000000e10200000c41aa404000000e02880000003086a9000000000054100000000000000200000000184080000000428818000000000002000000b00c400000011835480000000aa0b101000000640e2020000000000000000010d0388000000034829000000000000002000000000000000001812548080000000000010000000000001
  | 7, 31 => 0xc682c400000000000000800003020b10000000038062000000000000002000018505880000003188a9000000041501200000000c8244040000016354800000001c0a90100000621152020000080988400000010441480000000b20a901000001641220200000c2192404000005945080800000000b08180000000c81030000000000000000001904880800000002a080000004350c202000000702c40000000000000040000000000008000006881202000000002c2000000012354808000000c0a9010000036481202
  | 7, 32 => 0x20a2060000184454800000000000000800000000610000000001a82000000000000000000022a40901000000181620000000208144000000055414800000023040901000000000000200000000000020000019150800000000000000000000480a20000000000000000000000000000000030a8090000000000000030000003024404000019005880000000240b1000000000000000000000b082400000011910480000003220b1000000000000001000000001c200000000032040c0000000090818000065041200
  | 7, 33 => 0x0
  | 8, 0 => 0x10a2040000000404400000000000001000000001210200000001a82040000000454400000000009080000000000e100000000002c200000000004840c000000082081000000000000200000000000020000000000000000000005081000000001610000000000000060000000038400000000005080000000000000100000000000040000000018400000000086880000000008110200000000000040000000254408000000009081000000000e10000000002082000000000048408000000003080000000010c100
  | 8, 1 => 0x202200000000000000c000000005081000000000e100000000002c200000000002840000000000000100000000000010000000102204000000040440000000008a8800000000016102000000000c200000000043040800000004a8800000000000001000000019220400000000284000000000000008000000016102000000000000600000000484080000000628810000000000002000000000000000000000384000000000000008000000085103000000000c20000000000184000000000848800000000016100
  | 8, 2 => 0x2c20000000000284000000000000018000000012100000000012a204000000000000c000000009081000000000610000000000000040000000324408000000003080000000010c1000000000202200000000003840800000008a880000000000a10200000002282040000000214400000000009080000000000a100000000000000600000004144080000000208800000000000001000000000000600000000584080000000408810000000016100000000008220000000003504000000000000008000000085103
  | 8, 3 => 0x2c20000000003544000000000808800000000115100000000001c20000000000000000000000050810000000000003000000020a200000000005840800000006a081000000000a100000000000c204000000001840800000002a881000000001610000000000000060000000204408000000064880000000000000300000000a8204000000000000400000006a88000000000121000000000218204000000003840000000000000000000000000010000000000002000000004840000000000000180000000d4102
  | 8, 4 => 0x10a2040000000000004000000020880000000010d102000000000000000000000000080000000050800000000015102000000000000400000004144000000000000018000000000003000000002c20000000001544080000000000008000000006100000000010a206000000043040000000000000000000000061020000000024200000000000000000000004288180000000d51020000000000000000000005840800000004a8800000000000000000000002c2000000000048400000000003080000000000e102
  | 8, 5 => 0xc200000000020440800000008608000000000061000000000102204000000004840000000000a88100000000d51000000000024204000000005840800000000308100000001141020000000082200000000000000c00000002a880000000008510300000000000020000000324400000000000000000000000e102000000002c200000000000000c0000000848810000000105102000000000c204000000003840000000002a080000000000000300000000142000000000350400000000000000000000000e102
  | 8, 6 => 0x6000000043040000000006a080000000010d100000000001c2000000000058400000000020880000000000000300000000142000000000038400000000000001800000000a1020000000024204000000001840800000004a8810000000000003000000002c20400000004144000000000070810000000000001000000001c200000000000000400000000508100000000c4102000000001c200000000021440000000000000180000001051030000000014204000000032040c00000004a8800000000055100
  | 8, 7 => 0x2a204000000000000c00000000708000000000411000000000000000000000043440800000006a08100000000c410000000000000060000000410408000000009080000000010d10000000000aa20400000004044000000000000000000000012102000000012a2000000000000008000000000001800000010c100000000000c20400000004044000000000030800000000000003000000020a206000000000000c00000006a881000000000e102000000002420000000004044000000000648810000000114100
  | 8, 8 => 0x202200000000000000c00000000308000000000c4102000000022a2040000000038400000000062080000000000e100000000002a20400000003544000000000628810000000015102000000001c206000000045040800000008288000000000000000000000000002000000032440000000000508000000000d4100000000000c20000000000000000000000000018000000016102000000000000000000001044000000000000000000000109102000000002c204000000000000c0000000070810000000085102
  | 8, 9 => 0x20a200000000002840800000000b0810000000000003000000020a20000000000484080000000828818000000000002000000012a20000000000000040000000030810000000081102000000000c2000000000410408000000084880000000000e1020000000082200000000003840000000004288000000000c41020000000000000000000000000400000000000180000000121000000000000002000000000000000000002a8800000000012100000000002c20600000000184080000000090800000000006102
  | 8, 10 => 0x4000000002840800000006a8800000000000003000000001c204000000003840000000000908100000000121000000000024200000000041440000000000b080000000008110200000000aa204000000000000c0000000000000000000000003000000002c200000000003840000000000a8810000000000002000000002c20600000000384080000000030800000000016102000000000000600000003144080000000648810000000114100000000000000600000000384000000000848800000000105103
  | 8, 11 => 0x242000000000324400000000062880000000000000300000001022040000000000004000000062880000000000e100000000010a200000000005840c0000000000008000000000000000000022a20000000003544080000000848810000000041100000000000c204000000000000c0000000808800000000055100000000020a20600000000000080000000860810000000104100000000002a20400000000000000000000208800000000081102000000002a204000000001840000000000908100000000c4100
  | 8, 12 => 0x2420400000002144000000000620800000000012100000000000c204000000005840800000000b08180000000951020000000212200000000041040800000002a88000000000541020000000102204000000000000800000000a881000000010d102000000000c200000000002840800000004088100000000d51000000000024204000000000000c00000000508000000000121000000000228200000000005840000000000b08100000000811020000000000000000000000000c0000000070810000000000003
  | 8, 13 => 0x2c200000000041040000000000708100000000121000000000000002000000005840000000002a080000000001610300000000a82000000000404400000000003081000000000e102000000000c204000000045040000000006488000000000d41020000000202200000000004840000000000000080000000000010000000000004000000000000400000002a0810000000016102000000018a20400000000284000000000000010000000104100000000002c206000000010440000000004a881000000000e100
  | 8, 14 => 0xc20000000004044000000000000008000000016100000000020a204000000003840c00000000000180000000151020000000202200000000032440000000000a881000000000a1000000000000000000000000000000000000000100000000c5100000000001420600000004244000000000000000000000000001000000000c200000000005840800000000508000000000411000000000000006000000000000c00000000908100000000c4100000000001c20400000001044000000000868810000000016102
  | 8, 15 => 0x1c2000000000000004000000080880000000001210300000000000040000000058400000000007080000000000e1030000000000002000000000000000000008488000000000061000000000208200000000005840800000000a88180000000000030000000000002000000004840800000000308000000000000030000000014206000000000000c00000002a880000000001210200000000a820400000004344000000000000018000000012100000000000000000000000000040000000070810000000000003
  | 8, 16 => 0x1c204000000021440800000000000100000000121030000000000004000000000000400000002a8810000000104100000000001420000000000484080000000030810000000006102000000002c2000000000000000000000020880000000000000100000001aa204000000043440800000008a0800000000000001000000002c200000000035440800000002a08000000000151030000000024204000000041440000000000000100000000000000000000024204000000000000400000000b08000000000c5100
  | 8, 17 => 0x2c204000000003840c00000000000180000000121030000000000004000000003840800000000a881000000000e103000000000c204000000043440000000008a081000000004110000000000142040000000404400000000003080000000000a1030000000000000000000002840800000000308100000000000030000000000004000000001840800000008a8810000000105102000000001420600000000484080000000628800000000081102000000018a204000000000000c0000000208800000000016100
  | 8, 18 => 0x1c20600000000000080000000808800000000006100000000000000600000002144000000000808800000000015103000000001420000000004544000000000030810000000015102000000000c200000000005440c000000000001000000000a1000000000014206000000005840000000000508180000000c4102000000001420400000001044000000000090800000000105103000000001c204000000000000c00000000a881000000000000200000000a820000000000484000000000000018000000081102
  | 8, 19 => 0x142000000000054408000000000001800000000e100000000022a2040000000000000000000005080000000001510300000000000020000000104400000000086880000000001210200000000a8200000000003840800000000000000000000c4100000000018a20000000000584000000000000008000000015103000000002c20000000000000040000000860810000000016102000000000000400000000384080000000648810000000012100000000010a20600000000384000000000030810000000015102
  | 8, 20 => 0x4000000000000400000000908180000000d4100000000001420400000004544080000000030810000000012102000000002420600000000584000000000000010000000015102000000022a20400000000584080000000408810000000109102000000002420000000001504000000000000000000000000003
  | 9, 0 => 0x80000000000000000000000002000000000000000000000000000000000000010000000000000000000000000400000000000000000000000000000000000000000000000000400000000000080000000000000000000000000000000000000000000000000000000000000000000000000002000000000000400000000000000000000000018000000000002000000000000600000000000080000000000018000000000002000000000000000000000000000000000000018000000000003
  | 9, 1 => 0x2000000000000400000000000000000000000010000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 218 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 218 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 879 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 864 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 879 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 425 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 425 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 29 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 29 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282366920006306117007724899691659264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_103013__k11_aux

theorem PEqualNP.Outside.V_meta_103013__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920006306117007724899691659264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920006306117007724899691659264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103013__k11_aux.upper, PEqualNP.Outside.V_meta_103013__k11_aux.lower⟩
