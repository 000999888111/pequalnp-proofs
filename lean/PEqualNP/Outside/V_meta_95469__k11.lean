import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95469__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x577f7f7f577f7f7f577f7f7f577f7f7f577f7f7f577f7f7f577f7f7f577f7f7f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x575f777f577f7f7f575f777f577f7f7f575f777f577f7f7f575f777f577f7f7f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x575f777f577f777f575f777f577f7f7f575f777f577f777f575f777f577f7f7f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (15, 11), (27, 11), (15, 13), (29, 13), (15, 14), (23, 19), (27, 19), (23, 21), (29, 21), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (31, 30)]
def r1sG : List Nat := [7, 7, 7, 15, 27, 15, 29, 15, 23, 27, 23, 29, 23, 27, 29, 27, 29, 31]
def r2sG : List Nat := [3, 5, 6, 11, 11, 13, 13, 14, 19, 19, 21, 21, 22, 25, 25, 26, 28, 30]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 2
  | 4 => 8
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xba6d1c08304fba49
  | 4, 0 => 0xccefab3396e5e6fe7d231ebc4dafd327487eed71445a190a429d6d173868b475
  | 5, 0 => 0xb41bdfa3599be9b25051d66b429d6d1726fc623b24f7b8671f16380d14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaf0f0f0f055555555ff00000088888888ccccccccaa000000a0a0a0a0
  | 0, 1 => 0xffffaa00aa00ffff00000f0f0f0f00ffffffff00ff00aaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x40332103
  | 4, 0, 0 => 0x62714c9034427b4627a442704928044627446254
  | 5, 0, 0 => 0x9627e5c927b5c627d5046274946275c92705c96275c96255
  | 6, 0, 0 => 0xc96275
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff5def00003ea50adefeb7bffa9435def
  | 0, 1 => 0xaffabe3ff502884015affabe3ff50
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bdef1ce6e4213e00000c66939d180000c62
  | 0, 1 => 0xff181e3ff0038c641ffff83e06f00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (15, 11), (27, 11), (43, 11), (15, 13), (29, 13), (15, 14), (23, 19), (27, 19), (23, 21), (29, 21), (53, 21), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (31, 30), (39, 35), (43, 35), (39, 37), (53, 37), (39, 38), (43, 41), (43, 42), (47, 45), (61, 45), (47, 46), (53, 49), (55, 51), (59, 51), (53, 52), (55, 54), (59, 57), (61, 57), (59, 58), (61, 60), (63, 62)]
def r1sG : List Nat := [7, 7, 7, 15, 27, 43, 15, 29, 15, 23, 27, 23, 29, 53, 23, 27, 29, 27, 29, 31, 39, 43, 39, 53, 39, 43, 43, 47, 61, 47, 53, 55, 59, 53, 55, 59, 61, 59, 61, 63]
def r2sG : List Nat := [3, 5, 6, 11, 11, 11, 13, 13, 14, 19, 19, 21, 21, 21, 22, 25, 25, 26, 28, 30, 35, 35, 37, 37, 38, 41, 42, 45, 45, 46, 49, 51, 51, 52, 54, 57, 57, 58, 60, 62]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [69540872651523]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 5
  | 5 => 278
  | 6 => 893
  | 7 => 438
  | 8 => 26
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa66bf695a5f34827479f89a3327f3d9d0a6606f2
  | 5, 0 => 0x20817db9202215df1f5a49c91f59c2e71ece783c1dd65f851da3ff721d276e851cea487c1ccecc0e1c6e28951c498fcb1bcce5381b41dbf51a077bf2196bf2f51965143c18bfb067185629101756c282171eeaf7163b8f50160a6cb416077ab614270276137ffc4212c9c1b71281fb99121ccbe41214464811cb456211c985de10ad388e1006c9ca0ff3f29e0fc550c00fb199d70fa44a600efb1e990e87fdd00d213aee0ca3b5de0c7460740b4ba5b60a25d7b309a7a5a1097748b2092eb725079f998b0784ed8807093d2d06f3c1a406a96f66062bd3ea054698be049280880351d1ce02ae6166029b503a02073113010061f500dc32520099371000305a6b
  | 5, 1 => 0x43feb98442e67c8642959b1d413642364120b0644097a8a34076cc9e4072c51d40726122405f08b53fc6ed363f0331c73eeeedf83e9a8d1d3e98733e3d9e13f03cf59fa73cf29efe3cb4a9063c4342d53c23948a386f4089383b68f43830f6ec37d115fe37b9bc98377c4b0136c17ec8369060973646674335be32e4355d1cd4351e6b0434da33003420ed103331371f320def7b31f93c4331cd047630ab14b3309f71963044e4b03014b9db2ec41dbe2eab88672dcee18c2dccecc42cb702e92c8e51512c79a9c22b8f16b72b2676e22a5ea280292b5aee276c711127161fbe26d47be926d20c7f26c028e12532a58e24931c172306f5d3213466bd21224930
  | 5, 2 => 0x739ca13f72d28dc472925402712744916f15ee4f6bf5adfc6bef7e7c6b006ef06ad706286a0153b269942f056910f7ba686d9fcd674555006708a8e965c0087265a4448264a827436497d1cf645bd5c96456e1066451f63763b22e5762a0ddbf605f6e835f45d43c5e8c8e4c5def06025d1a16f75c8e82ab5bce23165b4ac63c5b2214a45a02e4ea59df37c558d990cc5697595555aaed6853f218a353c668e1538f6d32531f2e0a5297658e52735623516e321f50f654895094e1684d0bc2944bab91354b628f614b1ba9764add531e4a279e1449e5dc5749e593d548ca60a34886f7a647f8d78f47ee1e4147ae8e59479d9f50470f90ae4620119a45ea85d5
  | 5, 3 => 0xc56f8399c4f4d7a6c4a96c0ac34a4f88c2ff2227c20cf7d6c158c543bf250260bb54bfbdbb26b262b80aac61b5c67864b5a82bdcb2b73a54b1c3f0bfb1744881ae8228afac882e07abced44cab1898c4aa4808eca8549be3a83128f8a7fed1d9a4bde3039ff412a59f0b316d9e847f4f9ac9f35e99c4deee988cc56093e35c1190bb7e358eaafb138e1b24b08d91cfc48897e10f8815d221877e93fd876d541f872f30f6871d2eb88507af7782221d5c81f9a1a2812b28e18107197680be25747f28a4bb7ede27a37e01281a7d06b4c27b8cef0a7b5770647ac3297d79af6cc9797dd4b678f95c1f764609cd761cff4775e473477553c799750a60697456373a
  | 5, 4 => 0xf8b1c4b2f87ba914f83d07cff5f971a0e85549b7e5fc05cee110f92fdd81725edd4eb7d5db4b5605d6e85f36d4489ad1d2863919d214e2d1ce8dd7b5cd9ef4c0cc4c8453c9a9447cc8373744c7f4887ec77a450ec6354f08
  | 6, 0 => 0x97f4255096da1b1092d9a4b091559c408fa101408c0717608a714d3088b9c3708497536083a0ceb082a1dbb07eb9ad00784074c072c37f0070b6e2706b6b95906974e47067c58150670b57b065dec9e0630c5f6062bd3ea0613ba7105a8d0ad05a60b08059b1b5805810d2f0573298d0567fa510524aa2c051a4bc40509fc1604fcf8c604fa332104c81f0d04b67d2b0470dbe00467551604547ac403e8417903d6c52b03ca5e7d033c60d90334891e02ef67e502d338cd02d0580002b6b76e02a877cd023e5948022760e60215f5040208f23601eed61c01eda1a001befae20115eb39011256c7010eee160104b42a00b4d15a0084b00c00477616002afec6
  | 6, 1 => 0x132bec1812ded9d712c03ef8128e1422126c23b3123e6d5d11f61ac011b9d10d1182c6e9117b2fc8117a2f9311418fe4110df92610fafe6d10d6ef0210ad388e10ac4a07108dfb0010886d160feca8e60fb35e040f8be82c0f856abc0f77b7b60ef87a470ed48efb0eccb7400ea563de0e6b1e3e0e1bc7b70e073a540dc576640d8687440d83d28f0d8147990d27542b0d15d59f0d15cbd90ce919930cb543b20c86d19d0c76b2fc0c7460740bdb6b530bc8888d0bb7c0d50b7ca9b60b760dc10b0530bd0ae213d90acea3790ac0be340a5a9dcf0a4b7ec00a3edfed0a38672e0a1979980a07784409e1a8c709c80e5009b64c7909ad6c74099629580992267b
  | 6, 2 => 0x1d7550671d62fcac1d3fb73d1d276e851ceeaed11cc095d71bdc203c1bbefd001bb968751b8989a61b45590c1b086a1c1af080381ae554351a90d8471a81704b1a795ca61a3e89ee1a3d0b5f1a378b2f1a1a5a4b1a0b4c3a19b9c86819af0e9618e348b818c0d66d18917f9418667dc9185ae160184d71d4180bfcf81807907d17e5a7ad17da74f317d0e5d9178f9dc81788ef5017802805175478e9174feef7174b436a172eb745170d28fa170095b5167b58e81675fec3165bdebe165408be1579d6e915737464153315f2151b48d314daf7b014a1cfb5147c436a146dd678145b541c14498cb91411bdaa13e889c513e23a6c13b13c8e138d3a4f13327cf9
  | 6, 3 => 0x2cdcd2b02cdb62292cbe243b2cbb12112c934f022c9221e72c05dd8b2b8ad2742b526e412b4d30492b096d5b2ae49cee2ad82ba32ac299d12a6115a22a410c03298caa2529676491294cfc672944f1c328ebeb2e28e2725928c348fd2866bf56285c234b283a5cab27ef97a227bf8f0326caaf1426b8bfe5267869602675e93626057a5825e3482e25c57df725b2886d25272f9b2483aa55241a1c8a23a8da9423a42b1a2312993722e5cd9a223769d321f40ce021d6d258212acd6b2104769e20fb20e020d3d932204765262039fdd71fe205301fd121321fb502271f21d40d1f17db421ed2190f1ec41a3a1ec054711e90a2701de8e6291de8a87b1daf23d2
  | 6, 4 => 0x39a6d15b39955ad5396b594f3961e227394fcac639385a32390d0b5438a28bc4387b2ec538650d423837a20037a5ab2f378bca1936d7bb9d3690e87b3628707535bd9f703582312935389f9734a77dc434715073344e166f3429636f33bf6f823395cf303387c5c43385f826336d76603342c8b833049f3332b9d01932aa1aee32a33c3532998b1f329818b0326a887e322ff28d32008a2931fe90ef31be3162318eea8b314fc4ae314a7ac13123821830d6f4ba30b17a1b30a120d93094ea7b30341d6c3020be7a2fecb8c12fc73d522f79b7492f66f93a2f4894ad2eec00002ee471112edfaaee2eb2619a2eaac7592e346ced2e029c332d6297c82d3cb38d
  | 6, 5 => 0x46f0b77546d5cc5c465d31f0464e232f461c0ba245f52ae245dc9cc345d63c9845c7c85445b7ad3444e7cc1144e3171543c96d9d43a4ce5743a1de0c43575f6f43494eb1433fa33f42d567a8421efd3341c6c27541c6404c4192594c41814761417c5d424103154f40fb2d0a40aa990a409f53bf4090fe934072612240710ef0405999613fd129013fa021c53f0331c73e70cd873e6a3ca63e1fab7f3e12c7723e075cca3d7b1e3a3d3317003d2718ad3cc117773c904c443c71c0f03bc2caa43b88e1673b5cfef23b3a508c3b2a790d3ae2a9193aa16f493a888b733a7e52653a728eb63a6071293a5c4be03a36cad53a1aabca39f45ca439df606639aa4f6c
  | 6, 6 => 0x51eea6ae51a7fdc3518ce16f517990ed50e4827550c083ea507c18da4fd63c634fce462c4f8a3cb44f852c6d4f6d5fbe4efc5add4ed591294ecd1a174eccc47a4e8a104e4e6058c64e5c92fd4e226b744de485074de1bf624d4c66a74d24cf014d0c06544cdbf4c34cad02654c6f5f184c4ad1124c3ac3c24c353f404bed9b024be0b6b54bd37a904bd0eb074badc7f04b225d2b4b0b2c6f4ad794c24ab096b74a993d914a974fec4a861b654a4282984a1d4cf94a19e0d649e34a3c49b1cb3f499b5245494735504940b5f64926b51048e3219348d432f248c9430848948327480245b747e9b06047e8ab4047a969a64798997147623978471c6691470cd680
  | 6, 7 => 0x5fa8b2415f6ba4035f67b3fd5f4b94f25f45ed185f3c4a0f5f28adce5f16df6a5f07bf1b5e74b1945e71f8f65e5b00a55e4e12195e4de8975e2c5dbb5dfabc8d5df820a75dd275755dd0ab795dcecf725da62f275d9e8de65d915def5d6eca4c5d3edab75cfc81f05cf2b5ff5c965f865c8e82ab5c8e153c5bbb23a85b7096035b4dc5895b3a8c005b141d745b0f4bc15b058de05a746a2f5a5ed85d5a22c19f58dbfe4c58a0e856589b9a1a5851059457d8b51657d69b3757856266577b13e356c1f2db5697767c559b0952557f5c915550dfc355285395547db453547c7bae542a3bbc53cf85db53b79f1453ac12f05366637a534069a6527c935652552df2
  | 6, 8 => 0x6d5d4dc16d55df3e6d3ea2286d19a2926d175cc66cd3af3b6cd020406c6f73a86c5e9d666c5d56036c55d0e46c11f35b6bf5adfc6bf0de9e6bd58d876bc406c96ba2e3c56ab50f936a4ef8b069d42390697ea81569627b62691c4ec6691215b868a8f848689eda7667c9927667a1484c670c881e670627f366e4cb6d66cfa9b566a0b448667b89e26624a083661766a565cca1a3656ee7d06509753865033ab06452eb0d6412729763e8e7d0632c34926324045062acb986628562b1627b8a146206c70a61b265a16185b90f617feb5d6141625c6136ff886130f73c60c081b760650466605b9c49605add07604db8a7602bb2d35fb4db715fafa1015fae7b46
  | 6, 9 => 0x7d14ecb87cd889d67cc86c177c345b077bdf05b87ba061757ad7b5f17acc2fde7a92b2b77a815e557a5d67a27a2973c97a2269da7a1a3cad7a028f3679a9ddf4799ea954799ba7d37976ef16796125a879200ff07912cf4278dcf48278b54dc178734632784a37a47846c68b77c76e4b776a2b53772d50a8767d73b376583ef0760f11d27603a2dd75d8200475d13e9275b029e475242e7474964ed57488ee357456373a7452eaad73cb3afb735f95e473410ce3723ff3427222910b71f7fddf71c71b6c715da114711aed5170ba280f70aef5c27086eda0706fc19e703bd37270261c9f6ff14a9a6f2e33d06f2dc9df6f0092436ead9fa76e7a0c1f6d87e1ce
  | 6, 10 => 0x8ae702cf8ac8737d8a7a9db88a460fa989f2d53c89e188dc89cec5d189995133897d322889082d8288fcfe5588d133a788ad1ada88593baf880cdd5b87e448f087dfb11687475200862eae4f861497468604fe9385f534cd857eb1fe8577d88584fccbd184bd5b5584ad754a849fcae68498e7e78430e6bc83e4a31683dcd41c839830e4838f5622838237c8836b0e438336b26582e41c918277192481fa26cd81d42cf9817986fa8162bb068103242c80f382ad807da9b38076a51f7fefa5537fee655c7fa1e4517f6ac6167f5d02fb7eee57b87eed42a27e78e3fe7e6b005c7e0123117de203ef7dd4c7e17d9e80da7d937e807d4ccd357d40d3177d384bf8
  | 6, 11 => 0xa296fa28a1b05b769f6861d19f67cab99f2bfd249e847f4f9d6407ef9d434cf19d4162fa9d1ecbc39c7f14889c72a3fe9bed46509bd345fc9bd2657b9bcf074c9bc6cc179bab20199b6f6d719b52b2589b3c76da9b27740c9960ca69992c9f8b992c3d6a9866ccb4985f075a97b3ec9a977f600c96bc370a9570bdb99534779b95225003949e7306946f1f6a93d52444936d80d3934f2dc4934c35989309a0c392f9ae42927e36f2924ad8ac92378418920a19959180cfe590e9d1f890d0378190ad385e906722e7905f7ccc905cc0438f9531948f8431c68f648a5d8e4888628d91cfc48d7ea7078cdb19438cb0f9de8c98c07c8c0b847c8c0521f78af32bff
  | 6, 12 => 0xc3248b03c2d1ac7ac1438dfbc0c020cbc060a091bf3fcb31be0baf95be06c3acbcecec10bce92dbfbc8b9d4cbc282286bba480ecbb6edc96bb2c83cfba815cc3ba16d929b9a1b450b93e8312b7ef4a6cb792a617b749d50ab533f09fb2d8c211b2295fe2b1c3f0bfb18cab9eb0b62913b03b1c5fafedb434af3ac1b9aee36e06aed68172aec08856ae8228afae129a99adce3011ad2c0b55ad213a3eaca10b94abb4f5adab42051eab3644beaa9b5389aa939139aa4ba25eaa34fef1a99d6bb8a940276aa89a1b07a81f89e1a772ab95a70434d1a6bf7766a6768364a6578189a5e97c41a546d185a4e102aba49af99ea47b2f5ca4511fd0a32a1228a2dee76e
  | 6, 13 => 0xfc5752f0fc02cecff6b5bc52f560c64ff5607dcdf3498f0eef959e75ef938b8cee596b47ed5e15c5ebaac69be985b957e9152016e8ce132ae8aa9c7ce6e2d17ae6dfb111e68f2b45e3963e6de1d78511df9bd708df880464dd8b140bdbc3805fdba63a65db8fa3d3da26725fd8784d94d7c8ad1bd752d774d66c3649d666a11bd59bfc3bd55324bed3ce8f10d29d8d76d214e2d1d1793065d02ede41cedfdc3bcca51854cc1e3ea6cbdea38bcb8d4fa0cb5b9707cb4b1321cb0f3c3ccafa3e10ca655f81ca2828fbc9804007c91ee96ac89b3aa8c80b3e80c802f5cdc6fa342cc6d99631c6bcc5edc484c5f5c45ac750c3409628
  | 7, 0 => 0x1579d6e9147be17a147387c814445611141f8fdd140ddc3213ec0a3313b478a212374acd121b9e4011f61ac011f546a611c9fc59106602d20feca8e60edcd7070ed48efb0ecd7e060eccb7400e6b1e3e0e62c7b30de1f81f0dd0f89d0db6ae630d359d660d31a8270c0c577e0ae68dfb0ae213d90a5133e10a4a180909d69a7109c8d28f099993f308a31ba20801277907852a5a07540f080700687906d33f7406c8af810670b57b066458cd0626d8910621f9fe0544cdf6046cf47e0451cc9a0402104d03d6c52b03a5f4b302fbbdeb02f5fddb02c7e1c6028b04db0253480f020c3b2301dd076b01c0cf2f00f26ece00cbc9bb002f4827002afec60024e540
  | 7, 1 => 0x26b6092925b2886d2506b08624f1d90e24c4815c24bad1af2481a082242a74e023a42b1a2358f6eb226bc244225227cd2238380d21f40ce021da3c20216845b4212bd53220bd10b42039fdd7201138cd1fd121321f601c511ed943511ec41a3a1e5873bd1e586d1a1dbf2e791db36f6a1daf03d91d0c61251c8eac3c1c02e4e51bf4df671bd38e271b6588df1ae554351a507ec01a4d160f1a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b418c0d66d18bc18ae18b98c20189246be1877a317184d71d417c2485d17a485a017802805174feef716ed244d169ad4dc168319a4167ebc1d161ad833159b56a6158f0194
  | 7, 2 => 0x3e22f7d83d99f5103d7b1e3a3d32d0403d084ce73cc117773ca49d893c5cd0913c153f903bcc4b8e3aefec363a9cdd1a3a36cad53a2919be39a4d20d395780d43913ae5c38f32a2038db834b38495668375c328c36c151b13661bf2535db23933578c84e352ef43834d1c21a34bd92e333ac49493387c5c4335a9b0e33513a6032b9d019326a887e31dfadd331c32ec331701ec5315f0dca313507a630b17a1b30a941483092a0e2300c253e2ffd69612ff00c9c2f474c872f1086872ee5f83b2cfda1512cf45da32ceb381e2c9d909e2b694f542b5379482b4d30492ad82ba32ad2a9b42ac299d129f7564d292e66d928f2496d28f185fd28ca102528a5bcb4
  | 7, 3 => 0x5b8b47325b1760205b058de05ab5abb15a910ab55a24f22f5a0f56b1595bb8d457c4634857854950575dd378571071d556c7b294552c15ca53c6b36c539a73d9537f76e652b235145264f30151d26b815164663950c1bb7d509cfade50429db54fddd8694f85907a4f1c75a54e828a574de5a5bd4d8180284d2f3c8a4d2885244c42c72c4c1021324c02950f4b550f714b0d465449c137dd4905654b48e4421348a30f4847e56217477294e64740c42c46e757da46cd9c50461afaa945d1eda14514c0b444efaef644dbb46144aae862448b58424488eff64422c4e743a4ce574323f83b42a809fe417604ab4027bccd400015073fd89f2f3ef2c9303e51fe3b
  | 7, 4 => 0x83490ab08302b3d6828241fd824f20f68130b34b8128f3f3809d616c8077f719804dee4d7fee655c7df614bb7dc3c7c37db0481d7d937e807c3a52057c20a1c37b7c8fb07ac3e10879ff8fe979fc07f679200ff078e4f5a276abcfae75e0497974cad6bb74aebdfc7278be2071e3fb216ee55b736d5d4dc16c33a3606b4091ec6afb3f026ad542766a9da52b6986998d690b0d39686021f6679e3ab8679b211f6722ad0067103ec5664a2e4d6608c41365fc46bb655e0be1652bc2fb64bb1a68644d152062615f4b62125aeb61b0ce8d60c081b7602edf6e6013f4555fecffb25f67b3fd5ed2ab605e4f53365e4e7aea5df820a75db7a25f5d3edab75cfc81f0
  | 7, 5 => 0xafd73875af359018af0a244eaee5b794aeaf7316ae8228afadf473f8adcd7c31aca10b94ac8d40bfaa7319c3a99d0106a9536d8da8aceb64a888922ba837e8f9a6ea9da8a5cfa42ba54349f0a4234630a3dc3944a37ea8d1a32c9765a304b735a0c6aa129deb9d439ce2885c9c26fc249b4c7f429a7f96a99a31aaa69839f57d97e4107296f519d99679584794ea215094e23c71941af69192a935379244de839242763791869cbe911bcb618ff96af68f8b65ae8cac4f718c9dbddd8c0b847c8b9a7c8c8ac1d32889995133895dd9a188c8f86088ad1ada889ee77a87263362861a5c818614c0f085cf5b4385a3bc0f8507f4ca84fccbd184d2c17583b31a7d
  | 7, 6 => 0xf92dd199f3498f0eec663512ec58a0dbeb5f51f7e5f93c5de3963e6de173acfede7c5035dc5b1b28d857bca8d80e38fad5f72ec6d3ce8f10d24ac501d111535ad0c9d227cea8ef3bcdef810bcdc8ba32cbd6d1cbca2c216cc972257ac8e27018c69023d5c68acfd0c5825014c4cca2acc41fa15ac3753fb4c2d474bfc18ac36bc060a091c02871debead66f1be769f18be620e8cbc282286bb318130bb2e47fcba2b822db7f96484b7ef4a6cb7aa7e56b7794bf6b749d50ab6498d71b5111350b37b151bb34b2de9b275c1e6b0b62913b03b1c5fb0049811
  | 8, 0 => 0xf92dd199f56a71faee12c54dc68acfd0c02871deb749d50ab40748eeb03b1c5fa42346308ff96af68f8b65ae8302b3d669904ec95df820a75d017f5144efaef6448b58423ef2c9303e51fe3b3d084ce7358f846f2b694f54242a74e0196926bf17a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0f000f000f000f000aaa00000aaa000008880888088808880ffffffff00000000ffffc0c0ffffc0c0ffc0ffc0ffc0ffc0a8a8a8a8a8a8a8a8
  | 0, 1 => 0xffff0000ffff0000a8a0a8a0a8a0a8a0ffffff0000000000ff000000ff0000008888888888888888ffffaa0000000000ccccccccccccccccaa000000aa000000
  | 0, 2 => 0xaa00aa00aa00aa0000ff00ff00ff00fff0f0f0f0f0f0f0f0ee00ee00ee00ee00ff00ff00ff00ff00aaaaaaaa00000000aaaa0000aaaa0000fffffffff000f000
  | 0, 3 => 0xc8c88888c8c888885f5f5f5f5f5f5f5fff00aa00ff00aa00f0f0a0a0f0f0a0a0ffffffffcccc0000a8a88888a8a88888ffffccccffffcccccccc0000cccc0000
  | 0, 4 => 0x77777777777777770f0f0f0f0f0f0f0fcc00cc00cc00cc00aa88aa88aa88aa88fafafafa00000000fafa0000fafa0000aaaa8888aaaa8888cccc8888cccc8888
  | 0, 5 => 0xffff0000ffffcccc3333cccc3333c3c3c3c3c3c3c3c3aaa0aaa0aaa0aaa0fa00fa00fa00fa00ffffffffc0c0c0c0aaaaaaaaaaaaaaaa00ffffff00ffffff
  | 0, 6 => 0xfffffffffaf0faf000000000ffaaffaa00000000eeee0000eeee0000ff00ff00ff000000f0a0f0a0f0a0f0a0c8c0c8c0c8c0c8c0a0a0f0f0a0a0f0f0
  | 0, 7 => 0xffff888800000000ffaa0000ffaa0000ffff0000ff000000ccc0ccc0ccc0ccc0fcfc0000fcfc00000000aaaa0000aaaaffffcccc0000000055ff55ff55ff55ff
  | 0, 8 => 0xafaf0000afaf0000ea00ea00ea00ea00ffff5555ffff5555ecececec000000005555ffff5555ffff5a5a5a5a5a5a5a5ac0c0c0c0c0c0c0c0ffff0000cccc0000
  | 0, 9 => 0xf800f800f800f800aaaa8080aaaa8080ffffffff55555555aaaaaaaaaa000000ff0000ffff0000ffaaaa888800000000fcf0fcf0fcf0fcf0fff00000fff00000
  | 0, 10 => 0x3333333333333333ff00cc00ff00cc00eeeeeeee00000000f0f00000f0f00000aaaaa0a0aaaaa0a0e0e0e0e0e0e0e0e0fff0ff0000000000ffffaaaa00000000
  | 0, 11 => 0xffffffff80808080ff88ff88ff88ff888800880088008800f0f0f0f0f000f000ffffffffff000000f0f0c0c0f0f0c0c0a0a08080a0a08080aaa0aaa000000000
  | 0, 12 => 0x5555777755557777ffffaa00ffffaa00cc33cc33cc33cc33fffff0f0fffff0f0a0a00000a0a000000a0a0a0a0a0a0a0affff0000aaaa00003f3f3f3f3f3f3f3f
  | 0, 13 => 0x5757575757575757ddddddddddddddddff00ff00aa000000a000a000a000a000ffaaff0000000000ff008800ff0088000f0ff0f00f0ff0f0ec00ec00ec00ec00
  | 0, 14 => 0xfafaf0f0fafaf0f0fcfcfcfc000000003333cccc3333ccccfc00fc00fc00fc00c8c8c8c8c8c8c8c8ccccc0c0ccccc0c0cccccccccccc0000ffffff00ffffff00
  | 0, 15 => 0xfff0fff0fff0fff1f1f1f1f1f1f1f1faaaa5555aaaa5555f0f0f0f0a0a0a0a0fa00aa00fa00aa005555555555555555a5a5a5a5a5a5a5a5f0f08080f0f08080
  | 1, 0 => 0xa800a800a800a8008080808080808080aaaaaa00aaaaaa000f5f0f5f0f5f0f5feac0eac0eac0eac0a8a8a8a800000000aa00aa00aa000000ffffffffaa000000
  | 1, 1 => 0xffffffff88880000ffff8888ffff88888888000088880000aa80aa80aa80aa80ececececececececa8a80000a8a80000aa008800aa008800cc88cc88cc88cc88
  | 1, 2 => 0x55aa55aa55aa55aaecec0000ecec0000aaaa8888aaaa8080aaaaaaaaa000a00000ffff0000ffff00ffffccccff000000bb00bb00bb00bb00aaaaaaaa80808080
  | 1, 3 => 0x3c3c3c3c3c3c3c3cffffff00ff000000faf00000faf0000000aa00aa00aa00aae0a0e0a0e0a0e0a0e0e0a0a0e0e0a0a088cc88cc88cc88ccff80ff80ff80ff80
  | 1, 4 => 0xffff0000aa000000ffccffccffccffccffffffffffff0000fafafafafafafafafcfcfcfcfcfcfcfc1111ffff1111ffffcc888888cc88888800000000aaaaaaaa
  | 1, 5 => 0xeeeeeeeeeeeeeeee003f003f003f003fffffffff0000f0f0fff0fff0000000002222222222222222ffaaff00ffaaff00fff0fff0fff0fff0f0c0f0c0f0c0f0c0
  | 1, 6 => 0xff00fff0ff00fff0cccccccc88888888f5f5f5f5f5f5f5f5ff00ff00aa00aa00ffaaffaaffaaffaaaaa8aaa8aaa8aaa8aaaaffffaaaaffffcdcdcdcdcdcdcdcd
  | 1, 7 => 0xeeeecccc00000000ff50ff50ff50ff50cccccc88cccccc8800ff00aa00ff00aaffff0000ffcc0000afafafafafafafafffff0f0fffff0f0f0f0f00000f0f0000
  | 1, 8 => 0xf8f8f8f8f8f8f8f833ff33ff33ff33ffffffffff44444444fffc0000fffc0000ff55ff55ff55ff55f0f0f0f0f0c0f0c0eeeeaaaaeeeeaaaaffff000fffff000f
  | 1, 9 => 0x303ffff0303ffffffffcc00ffffcc0000ff55ff00ff55fff0fff0fff0fff0ff00f000f000f000f0ffffffff0f0f000005ff05ff05ff05ffaaaaaaaaa0a0a0a0
  | 1, 10 => 0xffff5050ffff5050ffffaaaaffffaaaaffffffffa000a000ffff5500ffff5500ff44ff44ff44ff44cfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0cfcfcccccfcfccccc
  | 1, 11 => 0xff00ff00ee00ee0033303330333033300000ffff5555ffff000fffff000fffffffffffffff00ff003f003f003f003f00ff00ff00ff00ffff0000555500005555
  | 1, 12 => 0xffffffff11111111cccccccccccc8888ff00fa00ff00fa008888cccc8888cccc00000000fafafafa5555444455554444fffffffff0000000ff00ee00ff00ee00
  | 1, 13 => 0xaaaaaaaa888888883377337733773377fe00fe00fe00fe00fffffffff0f0f0f0ccc8ccc8ccc8ccc8af00af00af00af00b0b0b0b0b0b0b0b00505ffff0505ffff
  | 1, 14 => 0xfafaaaaafafaaaaafaf0faf0faf0faf0ff00ff00f000f000eeeecccceeeeccccaaffaaff000000004444444444444444f5f5f0f0f5f5f0f0ffffffffccccc0c0
  | 1, 15 => 0xffffffff00cc00cc000000003f3f3f3fafafafaf000000003232323232323232ffffffffccccccccf0f0ffff00000000ff00ff00ff55ff550000ffff0000aaaa
  | 2, 0 => 0xfff0f0f0fff0f0f0ee00aa00ee00aa00fc00cc00fc00cc00ff0fff0fff0fff0f0f000f000f000f00ababababababababffffffff00550055c0c0ffffc0c0ffff
  | 2, 1 => 0xf0f3f3f0f0f3f3ffcfcf0f0fcfcf0f0ff03ff03ff03ff030000eeee0000eeee50505050505050505555000055550000cccfcccfcccfcccfaaffaaffaaffaaff
  | 2, 2 => 0xf0a0a0a0f0a0a0a0eeaa0000eeaa0000eeeeaaaacccc0000f0e0f0e0f0e0f0e0aa00ff00aa00ff00ffc0ff00ffc0ff00f0f5f0f5f0f5f0f5ffffffffaaaaaaaa
  | 2, 3 => 0xf0f0f5f5f0f0f5f50000fafa0000fafa0303030303030303ddddccccddddccccffffffffffcc0000aaaaaaaaaaaa0000aaaaaaaaaaaaa0a0ffffffff03030303
  | 2, 4 => 0xccffccffccffccff00cc00cc00cc00ccfcf0f0f0fcf0f0f0ffffffffa0a0a0a0ffff1111ffff111100ff00ff00ffffff000000ff000000ffff000f00ff000f00
  | 2, 5 => 0x3333333322222222ffff8080ffff8080ffff0000ffaa000000ff00ff00ff0000f0f0f0c0f0f0f0c00f0f0a0a0f0f0a0a3333333377777777ffaaaaaaffaaaaaa
  | 2, 6 => 0xffffffff00003333aaaaaaaaaaaa8888ff00ff00ff00cc00eaeac0c0eaeac0c0f0f0f0f0e0e0e0e0ff00ffffff00ffff0000ff000000ff00ffffffff000000ff
  | 2, 7 => 0xe0e0c0c0e0e0c0c0ffffffffaaaa0000f4f4f4f4f4f4f4f4eaeaeaeaeaeaeaeaffffffff55550000aaaaaaaaa8a8a8a8ffff00ccffff00ccff11ff11ff11ff11
  | 2, 8 => 0xf0f00000f0faaafaaafaaafaaaf00000000fcfcfcfceecceecceecceeccfaaafaaafaaafaaaf8f8f8f800000000aaff0000aaff00000000fff00000fff0
  | 2, 9 => 0x555f555f555f555fee00cc00ee00cc00f8f80000f8f800005500550055005500ffa0ffa0ffa0ffa00000fcfc0000fcfc000f000f000f000f3333222233332222
  | 2, 10 => 0xfff0fffccccccccccc0ccc0f0f0f0f0c0c0c0c0ff00ff00fa00fa0000000000ffffff00ffaaaaaaff000000ffffccccffffc0c0f0f0f0f0f5f5f5f5
  | 2, 11 => 0x8c8c8c8c8c8c8c8cffff0000fcfc0000ffff4444ffff44445454545454545454ffff0f0f00000000ffff0055ffff0055333377773333777700000000ffffaaaa
  | 2, 12 => 0xffffffffc0c00000aaaaaaaaaa00aa00eaeaeaeac0c0c0c000000000ffffcccc0000000000fffffff0f0f0f0f0f0a0a0aaaaaa88aaaaaa88bbbbbbbbbbbbbbbb
  | 2, 13 => 0xffffa0a0ffffa0a0cccccc00cccccc00fffff000fffff000ff00f000ff00f0000000000055555555ffffffff33333333ffffffffaa00aa001111111111111111
  | 2, 14 => 0xccccffffccccfffffffffafafffffafa30303030303030300000000000ff00ff0505050505050505fefefefefefefefeccccccccc0c0c0c0fffffffffafafafa
  | 2, 15 => 0xcccccccccc00cc00ffffffffffffff00eeaaeeaaeeaaeeaa0000cccc0000ccccffffffffcc00cc00ffffffff00ff00ff3333ffff3333ffff3300330033003300
  | 3, 0 => 0xff33ff33ff33ff33fff0ff00fff0ff00fffafffafffafffa3333000033330000ffff0000f0f00000ffffffaaffffffaaf0f0fffff0f0fffff3f3f3f3f3f3f3f3
  | 3, 1 => 0xfffffffffcfcfcfcffff3333ffff3333fffcfffcfffcfffcffffffff0000ffff000000000f0f0f0ffcccfcccfcccfcccffffffffffffccccffffffffffffaaaa
  | 3, 2 => 0xf0000000f0000000c000c000c000c000ffccccccffccccccfffffffffffff0f00055005500550055fffffff0fffffff00f0fffff0f0fffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x803c120e4068300e0b40502410074018180a0440180802004
  | 5, 0, 0 => 0x185430210b283c2a250909142623110240ea130a860242150d84c2a1105a80c261510045406130a87c22a1304848221e501874380908a86c1e090b81d406130a86034a030c8602e07501808121703a80c22070585941e150a04816a13090440e0b5
  | 5, 0, 1 => 0x1854221705a83c6a130382d406151a05c16a0319854122150183c641705a80c1e310b81d406131802c5ea03078ac121e50184c2a2e14a80c1e13168a54060f0382c2ca1007818122c50183c560705a8a81e130382d41a15048a450a03098444e265
  | 5, 0, 2 => 0x683c260705a80c2641000bd480330a82452a390784c0e0b50803c2a091628fc1e130382d4063e0485c0ea031e85478295018ec121703a80c1217038e941e120b82c4ca3909854302150183c2e0b0f283c12071c0dd406131101c16a0f1b0242e075
  | 5, 0, 3 => 0x18240a1703a80c9615048a5426152504416a10079241229501874121103a80c9006048b1406132382c4ca0309844162650183c8c0903a80c8a130382d406131a02c4ca0f099100e0b506854122904280c2a0b218594060f0982484a0f048480e385
  | 5, 0, 4 => 0x184ca85305a80c1e132909d406330a84416a51060541229509854241113a80c12170f0bd412110b81c6ea5009854401150193c2a1105a84c2a0909139406320485c5ea4d0784c0e0b501808264100284c2a11138dd4062b0481c5ea0f0982498075
  | 5, 0, 5 => 0x2f83c260705a80c26520882d406131a14816a03079780e5d50183cb80916296c265a048a54060f1005c0ea0309844b20b507818122c2c280c1e410b801406130a81416a09090442e0750803c260705a80c1e320b95d406560a84416a0f099540e0b5
  | 5, 0, 6 => 0x184c122934a80c26181081d4062b0a84416a030784cb20b50183cd00705a83c260b0f0dd4540f0485c0ea03098543067501998120803a80c263b208014060f0a99452a033204cc60b50184c220b31284c2a34058dd406610981c16a030784c00605
  | 5, 0, 7 => 0x183cdc1703a80c2e072b8bd46a130a84416a032404c0e0b50183c020705a80cda150882d4060f048b0d8a030782c3c1650183c265205a80c44090b81d41e130902c3ca030a8441616535854122904283c6a090b81d4060f3501c16a130a8d0240b5
  | 5, 0, 8 => 0x183c26410d280c8a090b81d42607058bc6ea0f220242e0752804c380908a80c1e740382d472130a84416a3f09854220b50184ce61103a8341e090b81d406130a9c842a0309968e2295018f864090ba80ce00c0382d4060f09904dea39078242e075
  | 5, 0, 9 => 0x195012530ba80c1e1d0382d4060f09824f2a0309870220b50784c82001ba80c1e0616011406133c04416a4d078242e0750184cee6305a80c0e0b0b0bd41e133b01c16a130901c162f506830122903a80c0c09088b1406130382c86a030985452755
  | 5, 0, 10 => 0x2804c121103a80c1e7b0481d41e320485c6ea030a88022175068302a093d280cc2090b81d4be0f0485c0ea0f0b81c16375018ece84114a84c2a550882d426152a8d016a0f09904240050484822070b280c1e06048b14540f0990400a0f2a8242e075
  | 5, 0, 11 => 0x4003c121703a80c1e09161fd406562d06052a0335054220b53584c2a1105a80c1e130389d41e32048482ea030784c167e50183c12172ca80c2615049f542623048440ea133b0ec8229501854681405a80c267c0882d436132d02452a032f054225d5
  | 5, 0, 12 => 0x18242e0721a80c1e09449654060f030f058a0f0aa20241750183c128703a80c221705899406130a89c86a090b81c5e3750183c260043283c26233981d4060c04a140ea03078242e8450183d060903a83c26820382d4060f04a040ea03098440e0b5
  | 5, 0, 13 => 0x4783c260705a8e4265a0c0a54068e0981d1aa03078240e3850183c128c03a83c24170395d4b60f0a82458a030e0242217507854240b1c280c2652058bd4060f4585d0ca0309a280e0b50182422071c283cec090b81d412120b81c5ea0f0b81cae375
  | 5, 0, 14 => 0x183c121703a80c261c10045406134b01c16a0309854129550183c0c2c2ba80c26110587941e130aa5016a030a824529350784cec4100280c1e13138794b60f0981c16a0309854222750184ce60717aa482615048a54060f04a440ea130a82520115
  | 5, 0, 15 => 0x1a74121703a83c2652058dd4060f278240ea8f09854220b50183c0e0b4e280c265a0882d4060f09a6c16a03078c8123850183c269a05a80c2a0908a314060f0981d32a0307a600e0b50183c2a094ba9ac1815048a5406130a8d016a030784c62075
  | 5, 1, 0 => 0x7818122c1ba80c26155084541a0c0a8a4aea030781c705750182422170f280c264100229406110b81c16a030784c8200501818122c02a96c1e090b81d41e132904816a0f0981c16a050183c26294faa781815048a541e132080104a031e84c0e0b5
  | 5, 1, 1 => 0x60200a8c52a030781c4e165078242e0750280c261505a89406980a84416a0309888e6075
  | 6, 0, 0 => 0x5683c2615048a581eac09824522660784d48090901d81e130a8a55637601aa82a09148218060f09a2c528660183d52a8048a58b60f198541229601a9c2615048a58060f5304c0e0b65280c1e090b81d81e130a8a4aea06018f826151482d8060f520ac120760784c2a09002098060f098240e7a6
  | 6, 0, 1 => 0x784c52120395d81e132d024521260183c26150889d806130aac4162f60003c2607058dd436130a824522f60184c3809148458060f09855602960183c2629058998060f0a824a61762684c2a0914845806130aabc220b60183c2a0914ab98060f520240e166018f55215048a58060f0981c16866
  | 6, 0, 2 => 0x1adc2a09148bd8060f099f16c296019142615048a5806135a82452116079d8e815048a58000309854401150183c2607059758060f1481cae1660183cb409148598060f048942e0760183d6815049e98067006054127a601acc2a090b8bd8060f0985412b26019901e090b81d94a0309854220b6
  | 6, 0, 3 => 0x9854127a178dd81e130a8a424ab60183c12110b81d8066409854220b60183c260705a358060f098557a2960183c2a0914af1806bb09854122960183ce815049e98060f0aaa04a2960184d48220481d8060f04ae82e2660198426155b0a58060f0485cf42660184d4641148bd806b90982452b86
  | 6, 0, 4 => 0x183c2678048a58060f0985412006019142615059e9826152a824521160183c26c2048a58060f09855820b601b002615048a58060f53054525d60183c2a2955859826152a8d0122960185452110b95d8060209854525760784c2a29138dd826155f824521160184c2a250882d8060f5f05412296
  | 6, 0, 5 => 0x183d4c1514b198060f27854520b6018642615388a58060f0485c0e1e66283c2615048a5806130a824008a601b102615048a5820130a824521160183c265a048858060f598542e5760000c1e07058594060f61824520760003c26120382d40615048442e0760183c0c090b81d8360f0985452576
  | 6, 0, 6 => 0x184c2a096404581e130a9e8ae3761c83c265a048a58060f09870122960183c26180382d8060f09a8c0e0b60784c2a3c148dd806130a818220b60184c2a09219e989a0f09854122960183c26155782d8060f09b1c822960185412290b8bd81e091485c0e376018f42a091485d8a00f0985440296
  | 6, 0, 7 => 0x1b0c2a09089e98060209a8c822960184cf809148459940f09854122960183c2a0914b258060f19854520b60183c26b5048a58060f0a8a44e16601854127a0b0bd81e15048a42ea060183c12291c0998361909854302960784c2a290909d81e133b054127a60985412123d0bd800030a8442e0b5
  | 6, 0, 8 => 0x183c2a290b95d81e09148482e0762d83c2a0914859806d409854127a60183da615049e9806150a024521160183cac151482d8060f09b4852d160183c26d0208a5806130a82452cf601b381815048a5806151a050122960183c2a0914b358060f6602452cb60183c26b61481d89a0f09854167a6
  | 6, 0, 9 => 0x784c2a123d15d806d709854122960183c2606048b1806d60e854121160183c2a3c148598066409950122960183c26090389d8060f0a8242e0760183c1229132719aa0f0a824521760784c2a09090918a00f0a824521660183c2609149f98060f06054122c60184c52112b8998060f09ad4167a6
  | 6, 0, 10 => 0x184c2a6e3d0bd806020a824521760184c2a0914b719b6030785478296018545211058598060f0a82452da601b5826150490d8060f6c854122960183d68155b0a58060f09854220b60183c2a7a2b8598060f0e854127a60184c2a0908b618200f09854122960184c2a09088b18060f09854680b6
  | 6, 0, 11 => 0x183dc015048a58060f2f0544a2960183c2629059898000309844162650184c76151495d8060f09854580460183dbe15048a58060f09854120e60183c261514b798060f09948520b6018642a181485d806130a82452dd60788c2a091485980613048a44c2f63584c2a09148458063d0982452266
  | 6, 0, 12 => 0x184c2a210882d8060f09855cc2960988c4415048a58060f0a850122960183dca15048a580613048a4220760184c12110382d8060f0985452e460184c68091481d8063e09854525760183d8615049e98be0f09854122960183d46411485d81e130a82452e360183c261504b899c20f0985412296
  | 6, 0, 13 => 0x184d463b208a5806133b854220b60183c2a68048a58060f0a8a41616601ad02a09148458b60f0a8244a29607ab02a09148598060f09a8c526060183c2615048b1900130a824521161503c26151482d806130a82452e860183c26292b899806a60a894522f67383c2615048a581e150485cf4376
  | 6, 0, 14 => 0x183c2615758a58060f598242e266018cc2a09148bd81e3509854520b60191426153d15d8060f0a8c4521760183c2a09750a58360f09824522660785412120b9e98060f3505412296019d02a09148458061909860522660183c26e91495d8060209824522660184c2a090c0858060f098556c7a6
  | 6, 0, 15 => 0x183c2607058bd8361909854122960185412290b8e98060f0a818782960183c26151082d8060f0985452ee60183dda15048a5806560a824522f60785412291c0dd8060f098240e0b60184c44151482d9d803078242e076019202615048a58060f00854122960184c2a09218e989a130a824f42f6
  | 6, 1, 0 => 0x985452112b8dd81e1504bcc521660183c26881481d8060f0981c167a61f83c26151482d806130a81c162f6018f82a091485d806130a82422f260183c26f1049e99d80309854220b67803c2615048a59000f09854122960183c26c70481d8060f098300e0b60184d6a093d0bd806130a825de116
  | 6, 1, 1 => 0x683c26151482d8060f2b054525760184ca409148bd8060f048a42e26601aa826150882d806130a8d0127a60183c2a6e0b9e98060f098c8127a60184c2af40882d89a0f09854f45760183c121703a1981e15048a5383762803c261c048a5806700605412296099d82a09148458720f09854520b6
  | 6, 1, 2 => 0x183df215048a58060f049e84c16607aa40c09148dd8060f0485c0e5d60183c26b53d15d806133b950122960183c26090f1e9806130a82452f860183c26f70481d8060f3a054122960184c2a20148bd8060f7b024526c66d83dea15048a58000f0485c0e3750184c2a09089e981e15048a424386
  | 6, 1, 3 => 0x183c26521495d81e130a82452fe60784c12fd148998261504848220760183c261514bf180613048a44c3a67d83c2615388a5806130a844165d607854122909271806192b054302960185452112b8598060f03024522c60985452120895d81e13048482207609be82a09148bd8060f0a91812296
  | 6, 1, 4 => 0x184c2a1105a358060f098a4ae6268083c2615048a5806130a826002960183c2615208018060f099e0520b601b581e130382d8060f09854000b6018ac2a09148bd81e130a824524c60003c12120b81d406130a824524360184c2a090590d854130a824522f60184c7609148999fe0f0a82452166
  | 6, 1, 5 => 0x1b502615048a581e15048a42ca060183e080914c0d800030a844161652683c26151482d806c30a824521160183d46090b81d8060f0985413026018545217058bd806d609854121160183c2609039898060f09855e80b60185412290b0bd81ea903024521260782452070b0dd8063e0982452266
  | 6, 1, 6 => 0x183cbc130382d81eb30a8242e3760183c2615441e98060f09854e67a60184c7609208a589a0f0a8242e7a60183c26b51482d8060f15854525760183c2a09842718540f098545257601c1c2654048a582a09148442e3760183c2b06048a5804130a824523760000c1e132902d4060f8285412296
  | 6, 1, 7 => 0x183c26070589d806130481cf42f60183c2615848a58068e0784c0e0b60184c2ab61484581e130a954520b60191426093d0998060f5309452266150082615048a5806130a9b8522f60183d6a090b9e981e135190452376078245212038598060f0e854122960184c2a09108bd8060f1585412076
  | 6, 1, 8 => 0x18642a1814859806130a824530c601a382615048458061311054525760183c2a320485d8060f098240e3861c84c1815048a5806020a824521660a82452120885d8200f09854520b60104c2a09148498060f09ad4130b601914261504c2981e3509854525760199026541482d8060f098a40e276
  | 6, 1, 9 => 0x183c26156402d8060f048a42e6260183c260914c3d8063d0a8244a2960184e1c54048a58060f0a880521760684c1815048a58060f09854425760183e1a15048a581eb30a824241762d83c26091481d8360f0a824521660183ca4091485d8540f09a8c822960184c2a090889d81a130a824522f6
  | 6, 1, 10 => 0x183e2415048a58060f61854167a62f83c26151482d806130a824223a60183c26073d15d8060f09968127a60183c66091489982609148444c3760183c26091201d8060f098f0520760183c2711048a58060f2f054525d60192026151e0a581e1351904521260183c02151e0a5a20030784c0e0b6
  | 6, 1, 11 => 0x784c2b15048a581eac09854122c60184c2a09000bd8540f0a824521760183d4c151e0a581a0f09854525760186426150c0858060f0a850520b62d9c01815048a58060f2b024522660183dec06048a580613148440e0b60198426151482d81eb31a854121760183c2714048a58060f0a82453136
  | 6, 1, 12 => 0x183c2a2514891806130e024522f61f04c2a09148dd89a130a824522f6018641e130382d80609148444c1660c8e426150c0a58260914848222660191426151495d80613048a4221e6098ec2a09148dd81e130a824529460183c2607058998060f09854580b60184c2b16048a58060f09854f4ab6
  | 6, 1, 13 => 0x183c26410382d8060f09c5c122960185412290b0e98263b0a824521260183c26290382d8064809854520b60183c02151482d8060f09bc412296561202615048a5806135a824522f60183c26150015d81e130a9b8f4376078d42a091485d8060f35054520b60183c2620148998060f098550a0b6
  | 6, 1, 14 => 0x184c2a09148458060f09854131960183c26c70382d8060f0a8a5321660183c261c1495d8063e0a824521668c03c2615048a58b60f09854127a60184c2a34048a58060f098c8122961f04c2a09148498060f060242e0760000c1e06048b149a0f0985452576018ec2a09148598060f0485c0e2f6
  | 6, 1, 15 => 0x784c2a6e091e9806130a844162f60183c2609148798060f09824161e601a9c2a091485d8a00f09854127a61c83c2a091485d8060f09904531d60183c26158e1e9806130a8248e2960183c5609148998060f0485c0e7a68d83c2615048a58060f09856340b60184c12110b81d806150485c0e2f6
  | 6, 2, 0 => 0x183c5217058998060f09a8c820060183c26b50481d8060f098c9102960183d30091481d81a0f0a824521761a8f82615048a58060f048a44c1660183e4015048a58060f5a054520b60183c271f048a58067006054520b60184c2a0914c7988a130a824f43760183c26b51495d81ea60a89452376
  | 6, 2, 1 => 0x9200c1e130382d8072309854122960184dee15048458061311024522660184c2a29720bd806c30a824f42f60183c2a170395d806133e024522f6078d426091489981e130a954525760183c2a0914c8981e1311854127a60183ce8151482d8060f0985452046018302a0914c85806130aa2052116
  | 6, 2, 2 => 0x1c83c2609148998061352024220760184c2a09160bd81e130a824424a60183c261513aad81e560a8245237601b581e090b81d8060f0a8242e0060183c1229038e1806131495c4c2f60183c26a314a198060f09824422662284c2a09091e981ea60a89452126018542809148bd8060f09a6812296
  | 6, 2, 3 => 0x183c2615398a58060f09854532960784c2a07058dd80661098545257601b5826150882d8060f09a6c1229601ca02615048458060f09854401160183c2b2714c99806151482c2c2f607ab02615049e98060f099f0525760000c1e130389d4060f09c94122960784cec151482d806130a824528a6
  | 6, 2, 4 => 0x1cb42615048a581e130a880523760191426091489981e560a82452126019142615371e9806131d854120060784ca409148dd8060f0a824532c60183d6a091485d8060f09cac122960183c2a0910a258060f09824532a60a82452110b0dd8060f09855740b60183c122903a71806132d02452116
  | 6, 2, 5 => 0x184c2a0914939807320a824533160197826150882d806aa060541229601990a8091485d81e13048a40ea060784c2a120382d81e152a824521760000c26110382d6600f09854122960183c2609148c19f6030784c0e0b60183c3a151482d8060f09854532f601cb826091481d806130481c162f6
  | 6, 2, 6 => 0x183d86151482d806130a8a4222760183c26af058998060f0a880521660183c265a048a589a0f09854dc7a601a3826150882d81e130a880521260183ca4091485981e2b0a824523760183cac150488581e13290245212601ad02a09148bd8060f09ccc122960803c2a091485d82a091484822166
  | 6, 2, 7 => 0x2d84c2a09148458073909854122960183e7015048a58060f09ad4dc7a6078545217058dda6e0f09854122966a83c26091481d8060f09854133660784c2a0914a41a2003078242e0764783c2615048a58060f048a4c41660183e6a15048a58060f09a90e60760184c2b34048a5806020995012296
  | 6, 2, 8 => 0xc1e130382d41e2b0a824521260184c2a3c14845a760f09854127a60186426181481d8060f09854126f60183d68151495d8067006054525760182452110b81d836130a950122960183c18151e0a58060f09854133a60183c261514aad9f60f1985412296018080215048a59940f0982452266
  | 6, 2, 9 => 0x191426b5049e981e130a9b8523760183c273d049e98060f09844162660785452120b82d826760a824522f6098545257178dd8060f0485c0e2660183c2a091605d81e130a824423760183c2a093d27181e132a824522660183c273c0481d806134e85412296269142615049e9826220a82452376
  | 6, 2, 10 => 0x186426150882d826220a82452126078d42a09148598060fa18541217601914261504845806130a844162660784e84151482d8060f54818127a60184c2a093d0bd8061504d04521660784c12073d0dd806130a82453406018f42615049e98060f09cfc12296018641e090b81da7c0309854220b6
  | 6, 2, 11 => 0x784c2a6e148498060f09854134660185452570b0bd8060f09856382960784cec151495d8060f049042e0760985452122b8bd8060f048a42e0760183c12170382d806480a824521760784c2a0914d1581e130a824242162d83c2615048a581e131482c4c3760784c2a093d2818060f0ad10525d6
  | 6, 2, 12 => 0x1b0c2a09148bd80613048a40e3a60184d8e150882d8060f1482c4c166000341815048a54060c0a824528560784c2a09000dd8060f0a824528160000c1e09038e14720f0a824521660184c2a341482d8060f0481cf41660183c26321482d8060f09854f45760784c1212039e988a130a82452376
  | 6, 2, 13 => 0x183c26a3209e98060f54824526c60784c3809148dd8060fa5824526c60183c12ea1489981e130aabc163760184c2a0914d2981e13519d8822960183c0c0914d258360f09854127a62284c2a091484981e1311854e62960183c261514d21806132a024534760185412110b9e98060209854127a6
  | 6, 2, 14 => 0x784c380914849806d60a824221760183c2750048a58060f0aabc161660183c261504d3d81e135208c120760183c26170382d8063b3a05412296018569c091484580615048a42e4360184c2ab6148bd80613a6854520b60183c260903d3181e130a824240060184c2a96048a5a4803078242e076
  | 6, 2, 15 => 0x183c2852048a5806131481c162f60183d3015048a582609148985e3767603c2755048a58000309854222750184c12113d09981e130a844163760183c2a095d05d8060faa054122960784c2a0914d4d8060f0e02452166019142615370a581f520985412296078541217038dd807510985412296
  | 6, 3, 0 => 0x183c26152902d8060f09856ac2960003c2a120b82d4060f09ad4dc2960183c1217038e182609148484c2f60784c5257130dd8060f099500e0b60183c26a40382d8060f0a844161660184c12292189981e130a848220b60183c66091481d89a0f09854dc2960785412120b81d81e152a82452166
  | 6, 3, 1 => 0x191426b5048a58060f09cf4122960000c1e090b81d4068e09854302960784c52122b8998060f09904520060183c26290f15d8060f0a824529c6269142615048a581e130a824535860784c2a0914d5da760f0985412296019c02a09148a18060f09a90121e607854520b0b0dd94a3d0985412296
  | 6, 3, 2 => 0x2803c26151482d8060f2b054127a6ad83c2609148998060f048a40e16601d682615048a58060f0985452576380302a09148dd9b60307854122c60183d66320485d8000309854680b5078545212058598060f54818122960184c2a09148bd8060f530544a7a60183c26153182d8060f0985453596
  | 6, 3, 3 => 0x183c26095d1898720f09824520760a8245216178dd8060f09854135c60183c26a3208a58061504844f41660183c26155882d81e1311854520b60183c26153981d806700a82452086380302a091484980615048a422176019158615049e9806151a024521760183c64091485d806700784c0e0b6
  | 6, 3, 4 => 0x184da0150c0a58060f90024522660183c27600395d9b6030784c0e0b6380341815048a58060f09854535f60184c12471489982a09148482c2f61503c2615049e98075e09854122960183d5209149fd8060f0996852576018541229218598063e098c81229601d742615049e98060f5985510176
  | 6, 3, 5 => 0x183c52170395d8060f0a8a4163862d83c26151495d8063e09855102960784c2a0914d918060f09854dc7a60784c2a0914d8d800030784c820050183c2762048a58061311054127a60183c261505c2d8061909968302960183c2a17059e9806130a8a44e2f60183c2a731485d8060f0985413616
  | 6, 3, 6 => 0x183c12170401d8a00f0a82452176019158615048a581e13148480e0b6019856815048a589a0f09854127a66283c2615049e9806131a148122960784c5207058dd81e133b054120060183c2a290baad8b60f54854122960184c2a09148158200f09824520760184d48150882d81a0f09854127a6
  | 6, 3, 7 => 0x60f098000e0b60183c261505da18060f099e8ae2660183ce8091481d872130a824521161503c2615048a5ace0f09854122960183c2615b302d8060f598542e0b60784c2b65048a58060209854520b60183d4c15048b180670078242e076
  | 7, 0, 0 => 0x183c276c0a82452e000183c26290589981ea909854122909380c1e13a1854122970183c2615048a50aea50184c2a09148bdc060f09950124114b80ce00f0a824521770183c2a091485c10e030784c2a0914daddb6030784c2a292bb80c261557824522f7018641e13048a40ef6a0183c26151495dc00030784c12073d35a4060f0a82452177
  | 7, 0, 1 => 0x183c2615048a634e03b783c26091481dc060f0a824521736380c1e130aabc525770784c2a091485c6ee03098541225148bddb60307aa42a0914b80cc8130a824522f70183c2609208a40ee00019142615048a58060f09824520705b80c1e130a826dc2970183c02150490452e0307b0c2615048a5c076d0784c2a0914b80c1ea90a82452167
  | 7, 0, 2 => 0x1341e130a82452c033803c260914899c00030784c2aaf05b0000615048a42e2f60183c2615128a4aee033203c26151495dc06130a82452113d380c1e15048a42d2670184c2a06048a45ee030784c2a09b88a5c061306054122908b80c2615048a4222f70000c1e130a82400d100183c2615049e9ee0030784c2a0914ba94060f0985452577
  | 7, 0, 3 => 0xc1e151485caec0f09854a809148ddc073209854122917b80c1e130a818525770183c27720a82452e0f09a902a09148ddc060f09854122977b80c320f09854127a76d80c1e15048a42ef240183c26091481dc00030784d6a0914b00c1e130a8a4225770183c2615049e84ce0307acc2615049e9c00030784c380914b03c2615048a424177
  | 7, 0, 4 => 0x183c2615049cc52e0f098541229038ddc06d609854122908b80c1e155782452177000401e130a82452c030784c2aa8048a5c060f098302a0914b800066409950122960000c1e150485c0ec030784c2a0914dcdc060f09bd82a0914b86c060f09854122970183c2615048a45ee03078f42615048a5c060f098541229793bb0060f09854520b7
  | 7, 0, 5 => 0x183c26151482d0ce0f09854a80914849c1e135205412290938000613048a44c2f60183d4c130a8a416ea50183c2a091485dc060f0985412ba14b80c1e130a824537570183d482b0a82452e030784c2a09209e9c060f548540c0914b80c1e130a825102970183c2615048a6e8e030784c2a09149e9c060f09854120b3d3800060f09854220b6
  | 7, 0, 6 => 0x183c2615048a6f0e0307854122903859c000307854280914b03c2615048a4240770000c2609148440ec00019842615048a58060f0a8244a290bb800060f61854127a6019901e15048a42ee000183c267c048a5806130addc122917bc40060f098556c2970003c26151482c6ec03bb03c2615048a5c060f09824520731b80c1e13048a44c167
  | 7, 0, 7 => 0xbd80c1e130a82452e000183c2a29058598000f09854521205b00c1e135782452267bd00c1e130a82452e03078540c091485dc060f0982452072bb80dac0f09854122970000c1e130a82458c030c83c26150c0a5c060f0a82452110bb80c040f09854122970183c26151482d1ae000183c26292b8998060f098541229bcb80c26a41105412297
  | 7, 0, 8 => 0x183c2615be82452e030784c2a0914df1c060f2f04c2a0914bbb006130a824522f70000c1e13048a40ec030784c122514899c00030784c120705b00006480985412296019901e13048a44ce000183c0215048a5a200309854122908b80c1e1351854822970183c2615048a556e030784c2a181482dc060f09a8c2a2905b9c01e130a82452377
  | 7, 0, 9 => 0xc261504844f4c000183c12290b8998060f5484c2a09163bec060f09854127a70184c2a09148444ce035304c2a09148bdc060f09818122913380006700605412296019c01e15048a42ce030784c2a091489dc06b309854122908b9c01e130a8245212701a381e130a82452e03320642615048a5c060f5984c640914b80c1e13048a422267
  | 7, 0, 10 => 0x1aa490130a82452e030985412290882dc060fa584c122903b80ccc0f09854122970183c7c130a82452e5b0784c1815048a5c060f09854123c14b83c2615048a42c3770183c263b0a82452ea50183c6615048a5c060f0985412291d38002615048a45e3767600c1e130a8a4aee000183ce815048a58061909854122908b80c1e130a82453317
  | 7, 0, 11 => 0x183c261504dfc52e700683c2615048a5c00036b04c2a0908b03c2615048a4241670183c2615048a44ce000185412290b0bd8060f09abca40914b934060f09854127a70004c2a09148485ec000784c2a292b8dda7c030784c2a0914bdf8060f09854122970000c2615048a486c030784c2a0914d1dc060f5484c122903b80c26150490452117
  | 7, 0, 12 => 0x6b1401e130a82452e030784c2a09208a5c060f09824521703b9901e130a824523770183c2615048a416e030784f0015048a5dd8030785412290bb800060f0e854122960003c261514848aec030784c12291340dc06450784c2a093d380c1eb309855102970184c2a090c0a45ee0309a8c2a09148bdc06190784c2a0914b800060f09854127a6
  | 7, 0, 13 => 0x3c2a091485c6ec2a0183c2615048a5cc80f09854122909380c1e13c0854122970784c2a06048a46ee030784c2a09388a5c060f09854520b3d380c1ea60a824521775280c1e15048a42ce03078564e0914859c060f09b1c2a0914b80c1e1306054520b70183c26a30a8a4aee03078555e0914859c060f09854520b17b80d720f0982452267
  | 7, 0, 14 => 0x183e50130a82452e03c103c2615048a5c1e130a818122909380c1e132a024520770183c26a4048a40ee0307854122908859dd8030784c1229133c90060f09854122976d80c1e150489452e030784d6a15049e9c060f09854127a85b80c320f09968122970183c2a091485cbae1b0784c2a090c0a5c060f0a8244a290b380c1e136805412297
  | 7, 0, 15 => 0x183f0c130a82452e0307e142615048a5c00030784c520705b00c1e130a824526370183c2615049ea14e030784c2a0914e11c060f098541229a4b80c1f8309854122970183c26150485cf4e030785412181485dc060f5185412290bb80c2615048a42257752bec1e130a82452e030784d16091481dc06d60784c2a2905b8001e15048a424176
  | 7, 1, 0 => 0x183c26a40a824f4e03078540c09128a5c060f0985412291c380c1e1311054122970000c1e09148982cc030784c2a290589dc06130a824527a17b80c1f0409824522670000c1e13048a43cc0309a8c7615048a5c061306054122917b80c1e4009854122970000c2615048a422c0307e1c2615048a5c000309854680914b000060f098c812296
  | 7, 1, 1 => 0xc400c1e130a82452e036b04c2a09148bdc060f548302a0914b80c1e130a825622970183c2a091485996e030784c2b44048a5c060f098545257bab934060f09854122970183c2615149e8aee0f098555e55048a5c060f09854122912380c1e1504c2052167019c01e13048a40ee030784c18151495de20030784c2a2905b80c1e130a950127a7
  | 7, 1, 2 => 0x184c2a09148bc74e030784d6a15048a5c060f5984c2a090bb80c2615048a45f3170000c1e132d02452c033803c2615049e9c060f09854525755bb6c060f09824520770183dec15048a42ee030785412290b8bddd8030785412290b380dac0f09854525770183c26151495ef0e000183c2615398a5806a909854122908b80c1eb309854520b7
  | 7, 1, 3 => 0x8800c1e130a8a4aee030784c2a091485dc060f098244a2903b80d66130a824522f70183c2615048a64ce030784c1229130bddd8fb0784c2a0914be24060f09854122970199026152a02452e000000c1e130382d54a030784c122903b80cc80f09950122970784d4615048a46ee000183c261514aada200309854122917b80c1e135782452077
  | 7, 1, 4 => 0x184c2a09208a45ee030784c2a292b899c000307824521703b00c1eb309854525776d80c1e130a824f4e002d83c2615048a5806130a824521103b80c1e130a9f0122970183c2615049e82ce030784c12290881dc060f09854122985380c1e6109854122970784d4615048a424e000184c2a093d0bd8060f09825742913380c2615048a44c2f7
  | 7, 1, 5 => 0x183c2615048a63ae033803c1815048a5c06660785412290bb80cc80f09854127a70184c2a091484486e030784c2a090382dc060f0985482292bb80c1e130a8a4165770183c27800a8a4aee030784c2a09148a1c060f2404c2a0914b80c1e130a950122970183c26a40a82452e030c83c26151495ddf6030784c2a2905b800060f09854f4576
  | 7, 1, 6 => 0xc600c2615048a45ee0f54ab02615048a5c1e130a82452123d380ce00f09854122970183c2615048a410e0f098302a0914849c06b31f04c2a0914b80c1e15048a42c2f70183c2615048a716e0f0985412293d0ddc060f09e282a0914b83c260c0a824523770183c261503024f4e030784d461504801c060f09856780914b80c1e130a82440297
  | 7, 1, 7 => 0xc7a130a82452c030784c122905899c060f098ac2a0914b80c1e130a9b8527a70184c2aaf048a422e000000c1e090b81d4078e0784c2a0914ba95b60f09854122970000c1e15048a538c0307a9826091481dc060f09854122936380c320f09824522670184c2a091495c5eed60784c2a09148ddc060fc684c2a0914b80c1e130a82452607
  | 7, 1, 8 => 0x7d80c1e15048a42ee030784c12181481dc060f098555e0905b80f220f09854122970000c1e091481c2cc030784c2a0914e41f1e030784c2a0914b800060f0985452576019142615048a4f4e0309854122514845c060f06054122514b8001e130a82452a06b500c1e130a82452e000183d5206048a58000309854122917b3581e130a82452127
  | 7, 1, 9 => 0x784c2a09208a46ee0f09854122909099c060f0ad1012290bb80c1e130a81812297c980c1e130a82452e030784d9815048a5c060f09854121105b8641e130a824523770003c2615049e86ec0f098541229130ddc00030784d464114b00cc80f09854122972683c2615048a4f4e035484c2a09148bdc060f098541229c938000615048a422176
  | 7, 1, 10 => 0x1341e130a824f4c5b0183c2615048a5c060f098572c0914b80c1e130a8272a2970183c26091481c5ee030784c2a0914885c060f09854122990b800060f09854dc7a60183f28130a82452e0307854122905859c1e130a82482290938a81e130a824822970183c26a30a824f4e0307cc82615048a5c1e13519d82a0914b8001e130a824247a6
  | 7, 1, 11 => 0x60f09a8c2a0914b800540f09854122960183c260c0a824f4e030784c2a0914a19e20033084c2a0914b80c1e130a82452007
  | 8, 0, 0 => 0x183c26a40a82452e030784c2a091485dc00030784c2a0914b00006130a824521167d80c1e130a82452e030784c2a09208a5c060f09854122905b80c320f09854122970000c1e130a824f4c030784c2a0914899e20030784c2a0914b800060f098245207601b581e130a82452e030784c2a09149e9c060f098302a0914b80c1e130a824522f7
  | 8, 0, 1 => 0x60f09a8c2a0914b8001e130a824521260003c2615048a46ec030784c2a06048a5c06640784c2a0914b800060f09854525766d80c1e130a82452e000184c2a09148bd806700784c2a0914b80c1e130a95012297
  | 9, 0, 0 => 0x60f0985412296
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd6f9dd7bcfd0380d11c8ffd08ffe90adaf7acf7ffffff02020fff9dfffdffdbf7fdfffffffffffff
  | 0, 1 => 0xffd08ffe90fffffffffffffea02020f9100f9490adaf7acf7ffffea02020adaf7acf7ff9100f9490
  | 0, 2 => 0xf93e2f95f806c1d06a07d6f9dd7bcff93e2f95f8f93e2f95f8fffff02020ffd08ffe90fffffd31e8
  | 0, 3 => 0xadaf7acf7f2906228430f93e2f95f8d6f9dd7bcffffffaee30ffffffffffffffffffffad800ace10
  | 0, 4 => 0x52508530802906228430a92e2a8578fdbf7fdffffffff02020ffd08ffe90ffffffffffadaf7acf7f
  | 0, 5 => 0x2f70016fad800ace1084a9584b4ffffffffffff93e2f95f8fffff86b6fffffffffff06eff06b6f
  | 0, 6 => 0xfdfdffffff02020fffff02020ffd08ffe90f93e2f94b0d6f9dd7bcfadaf7acf7fd6f9dd7bcf
  | 0, 7 => 0xfffff02020ffd08ffe90ffd08fb490adaf7acf7fffd08ffe90002f70016ffffff0202006c1d06a07
  | 0, 8 => 0xffd08ffe90f93e2f95f8ffd08ffe90fffff02020002f70016f290622843084a9584b4fffd08aee10
  | 0, 9 => 0xf93e2f95f8fff9dfffdffffff02020ffffffb4b0f9115f9497fffff02020ffffffffffffd08ffe90
  | 0, 10 => 0x5250853080f93e2f95f8fffff02020d6d08d7a80fff9dfffdfd6f9dd7bcffffea02020fffff02020
  | 0, 11 => 0xfffff86b6ffdbf7fdfffa92e2a8578d6f9dd31c8ffffffb4b0d6f9dd7bcfd6f9dd7bcffffff02020
  | 0, 12 => 0xfffeaffff8ab6eaaa578fff9dfffdfd6d08d7a802906228430ffd08ffe907b56a7b4b0
  | 0, 13 => 0xadaf7acf7ff93e2f94b0d0380d11c8fffea02020f93e2f95f8292952855ff93e2f95f8
  | 0, 14 => 0xfff9dfffdffffff02020527ff531eff93e2f95f8adaf7acf7fada95acf5fadaf7ace30fffeaffff8
  | 0, 15 => 0x2fc7f2ee372906228430ffd08ffe90d6f9dd7bcff93e2f95f80000000000d6f9dd7bcfd6f9dd7bcf
  | 1, 0 => 0xf93e2f95f884a9584b4ffffeaffff82906228430fdbf7fdffffffff02020f93e2f94b0ffffffb4b0
  | 1, 1 => 0xfffffaee30ffffffffffad800ace10fdbf7fdfffffffffffffffd08ffe90f93e2f95f8adaf7acf7f
  | 1, 2 => 0x6c1d06a07ffd08ffe90fffffffffffffffd31e806eea06b68ffffffb4b0f93e2f95f8fffff86b6f
  | 1, 3 => 0x7b56a7b4b0fffeafb4b0ffd08ffe9006c1d06a07d6f9dd7bcfd6f9dd7bcfadaf7acf7ffdbf7fdfff
  | 1, 4 => 0xffd08fb490fdbf7fdffffffffffeb0ffffffffffffffffffff002f70016fadaf7acf7f00000fdfdf
  | 1, 5 => 0xffffffffff0240802000fffff0216ffffff020205250853080fffeaffff8ffffffffffd4b95d5bcf
  | 1, 6 => 0xf93f7f95ffadaf7acf7fd6f9dd7bcff93e2f95f8ffffffffffffffffffffffffffffffadaf7acf7f
  | 1, 7 => 0xfffff02020f93e2f95f8adaf7acf7f06c1d06a07ffd08ffe90ffffffffffffd6affeb02900028410
  | 1, 8 => 0xffffffffff56d1d57a87fffff02020ffd08ffe90f93e2f95f8d6f9dd7bcfffffffffffffd08ffe90
  | 1, 9 => 0x2f70016ffffeaffff806c1d06a07d6f9dd7bcf06c1d06a07fffff2a43006c1d06a07fffffd7bef
  | 1, 10 => 0xffd08ffe90fffffffffffffffd31e8ffd08ffe90f93e2f95f8adaf7acf7f2906228430ffffffffff
  | 1, 11 => 0xf93e2f95f85250853080002f70016f002f70016fffffffb5f879162794b0f93e2f95ff0000000000
  | 1, 12 => 0xfffff02020adaf7acf7ff93e2f95f8adaf7acf7f00000fdfdf0000000000fffffd30a0f93e2f95f8
  | 1, 13 => 0xfffffaef7f5250853080f93e2f95f8fffffd7befadaf7acf7ff93e2f95f8d6f9dd7bcf002f70016f
  | 1, 14 => 0xfffffffffffffffffffff93e2d11e8fffffffffffffff020200000000000d6f9dd7bcffffffaef7f
  | 1, 15 => 0xfffff06a270000079490fffff020205250853080fffffaef7fd6fff02020f93e2f95f8002f70016f
  | 2, 0 => 0xfff9dfffdff93e2f95f8f93e2f95f8f93e2f95f82906228430fffffffffffffff0202084af784b6f
  | 2, 1 => 0x2906228430fff9dfffdff93e2f95f8002f70016f00000000000000000000adaf7acf7fffffffffff
  | 2, 2 => 0xd6f9dd7bcfffd08ffe90fffffaee30d6f9dd7bcff93e2f95f8fdbe2fdff8d6f9dd7bcfffffffffff
  | 2, 3 => 0xd6f9dd7bcf002f70016f0000000000adaf7acf7ffffffffeb0fffffffeb0fffffffffffffff02020
  | 2, 4 => 0xafeffaef7f0481504a07fff9dfffdffffffd7befffd08ffe9006c1d06b4f0001500007f9162f94b0
  | 2, 5 => 0x5250853080fff9dfffdfffd08ffe9006c1d06a00d6f9dd7bcf29062284305250853080ffffffffff
  | 2, 6 => 0xfffff02020fffffffffff93e2f95f8fff9dfffdfd6f9dd7bcff93f7f95ff002e200168fffff02027
  | 2, 7 => 0xd6f9dd7bcffffffffeb0d6f9dd7bcffffffffffffffff02020ffffffffffffd1dffe97f93e2f95f8
  | 2, 8 => 0x6200020ffffffffff00000fdfdffdbf7fdffffffffffffffffff02020ffd08ffe90002f70016f
  | 2, 9 => 0xf93e2f95f8ffd08ffe900000000000ffffffffff002f70016f00000000005250853080
  | 2, 10 => 0x2ce17adaf7acf7fd6f9d86b4ff93e2f95f800000fdfd8ffffffb4b0ffffffffffd6f9dd7bcf
  | 2, 11 => 0xadaf7acf7fffd08ffe90ffd08ffe900000000000ffd6a02020ffd08ffe90525085308000000fdfdf
  | 2, 12 => 0xfffff86a20ffffffb5f8fffff86b6f00000fdfdf0000004b4fd6f9dd7bcfffffffffffffffffffff
  | 2, 13 => 0xfff9dfffdfadae2acf78fff88fffd8f9380f95d80000000000fffff530a0ffffffb5f80000000000
  | 2, 14 => 0xadaf7acf7fffffffffff52508530800000004a070000000000ffffffffffadaf784b6fffffffffff
  | 2, 15 => 0xadaf7a8578fffffffff8ffffffffff002f70016ffffffaa578fffff06a27527ff531ef5010051080
  | 3, 0 => 0xfb7eafb5f8fffeaffff8ffffffffff5250853080ffd08d7a80ffffffffffd6fffd7befd6f9dd7bcf
  | 3, 1 => 0xffffffffffffd08ffe90fffffffffffffff0216f0000028410fdbf7fdfffffffffffffffffffffff
  | 3, 2 => 0xd0100d10808028080148fdbf7fdfffffffffffff0000000000ffffffffff292f72857f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x18c038c2c0380c01c0180001b8000000000038fffff00000ffe10fff04fc3f0fc1fc0198f03efb
  | 0, 1 => 0xffc00ffe000018c038fafffe000000f8000f80000180300639ffda000000a5a53a473d1800018000
  | 0, 2 => 0x181a0180f807c1f07e07c639cc79c6b83e0b81f8f83e0f81f819daf0000019c001be00fffffc01c0
  | 0, 3 => 0x8580384639ffe73fc73df81a0f80f8c618cc78c2fffffa46000180303e39ffe53fff3da5800a4600
  | 0, 4 => 0xfe7fcff9c639c6338639a0240a0138199a3186f9dffbf00000dfc00dfe0019c031be39a5803a4639
  | 0, 5 => 0x3ff001ffa59aca46c29c6309c104181ac1b8fad83a0d81f8fffff8410419daf1befb07fff07fff
  | 0, 6 => 0xfffffde3bc00000f9fef00000bdc00bfe00f83e0f8000c038cc39c2842108413c0039c039c6
  | 0, 7 => 0xffc0300000f9c00fbe00ffc00f8000a4250a413ce7800e7e00001af000fbffe5300000e7e5fe7f07
  | 0, 8 => 0x39c003be00983a0981f8ffe50fff04a5bdf00000e63ffe41ffdfe33dc73d8421084104ffc00a4600
  | 0, 9 => 0xc0380c01f819c001be00fffffe410419daf18000f801ff800719c0300000e63dce79fefe000ff800
  | 0, 10 => 0x5a5ac5b8c2f8240f8138bdfff00000c6000c780019d8c1bec28439c879c6fe3e000000ffdaf00000
  | 0, 11 => 0xfffff00000f9be3f87f90000000038c639cc01c0ffffff8000c6210c79040000003800181ac00000
  | 0, 12 => 0xe63fce41c6ffda0ffef8a264ca393afff9cfffc6000000380019c2318639ffc001be007bdef7befb
  | 0, 13 => 0xfe670fc104e7a53e473df83e01800000180000c0f9fe000000f8000f803839f9c387c6a03c0a01f8
  | 0, 14 => 0xdff9cdffc6e7bdf000005a6535b93de03c0e01f885a138473da5a10a4704a5a53a4600fffe0ffff8
  | 0, 15 => 0x3fc7f3fe3f7bc637863919e501bf04c639c038c2d81a0d80f8e6250e4104201cc238c2c6000c7800
  | 1, 0 => 0x180000f8000000000019da01bef83fc733c63d9c3b09c1fc0198f00000181a018000fffff18000
  | 1, 1 => 0xfffff00600ffc03ffe390180000600181a0180f8a5bdfa7fff0180003e001800018038a1a43a0739
  | 1, 2 => 0xe1e4fe3f03a5800a7e0019c031be0019daf000c007fe007ff8ffe53f8000581a0580f819daf00000
  | 1, 3 => 0x639cf63efbfffe0f8000de000df80001c0f03e038038c839c28418c878c2058130463df83e0f81f8
  | 1, 4 => 0xffc0018000fdbf3fc7fdfffffffe00dffbfdffffe7bdfe7fff423ff401ffa1803a0639000001befb
  | 1, 5 => 0xbdfffbffff03c0f03e03fffff001c6fe3fc00000185ac1b8c2f9fe0fbff8fe3fcff9fec4390c41c4
  | 1, 6 => 0xf83fcf81fea5a5300639e63dce79c6f83e0180f8f9feffbffb199af1befb19fff1bfffa5a53a473d
  | 1, 7 => 0xbde5300000fe3f0fc1fca5a43a473907c0f07e03ffc00fc60039def3befbffc63ffe3939c0038600
  | 1, 8 => 0xc7b9fc7fff5fdbf5fec7fffffa4104ff800ffe00fe3f0fc1fcc639cc41c4bddafbfefbffc03ffe01
  | 1, 9 => 0x187ff181ffffe40fff3807e5f07f07c7f9fc7fc70601c07806fffff3860027c5f27e0719daf038c2
  | 1, 10 => 0xffe10fff04ffdafffefbfffff000c0ffe40fff00fc3f0fc1fcbde73bc73d2184320639e7a53e7f3d
  | 1, 11 => 0xf83e0b81f85a1ac5b8c2003ffe41ff01fff007ffffffff81f8781e0780f8f83e0f81ff0025000104
  | 1, 12 => 0xfffff40000a5a53a4639f83a0f81f801a530073d00000dffffe6250e4104fffffc0000f83e0f81f8
  | 1, 13 => 0x19daf006395e5bc5f8c6f83e0f81f8fffffc79c6a5a53a473d381e0380f84218c438c2203ff201ff
  | 1, 14 => 0xdfdafdfefbde3bcdf9fef83e0c01c0bde53bff3d1fdbf00000a4250a4104e639ce79c6fffffa4704
  | 1, 15 => 0xfffff04605000007befb39def000005a5ac5b8c2fffffa473dc63ff00000f83e0fc1fc003ff000fb
  | 2, 0 => 0xfe39cff9c6b81a0b80f8e0240e0138f9fe3f87f9380603803819daf1befbfffff04004843ff841ff
  | 2, 1 => 0x39def386fbe7b9ce7fc6f87e0f81f8003ff001ffc6210c4104e6000e4000a5e53a473d1fdbf1feff
  | 2, 2 => 0xc018cc38c2b9c00bbe00bddafa4600c439cc79c6183e0181f8fc3e0fc1f8c639cc79c6fffff1befb
  | 2, 3 => 0xc63dcc79c6003bf001ff1842018000e7a53e473dffffffc60019daf1be0019daf1bec2fffff18000
  | 2, 4 => 0xa7e5fa7f3f0581304605e639ce79c6fffff038c2ffc00ffe0007c1f07fff0001f00007f8060f8038
  | 2, 5 => 0x5a5ac1b8c2ffc00ffe00ffc00fbe0007c1f07e00c6390c79c439c23386395a5acff9c6f9daffbefb
  | 2, 6 => 0xfffff000c219daf1be39f83e0f81389de109ff04c639c879c6f83fff81ff003e0001f8fffff00007
  | 2, 7 => 0x8421087904fffff1be00e63dce79c69dfbf9fffffffffe400019daf03efbffc13ffe05fa3e0f81f8
  | 2, 8 => 0x630003919daf1befb00000e7fffbdbf3bc7fdd9fafdbffbc7b9f000001fc001fe00003fc001fe
  | 2, 9 => 0xe7e53e4705b8240b8138c7800c7e00e0240e0100f83ecfb9fa003df001ff01c03006015a5ac5b8c2
  | 2, 10 => 0x3fe3fa5a53a413cc639c84104f83e0d81f800000ffff8f9daff8000ffe53fff04c639ce79c6
  | 2, 11 => 0x2184320639ffc00e7e00ffe50fff04e6250e4104ffc6300000ffc10ffe045a7fc5b9c600000ffefb
  | 2, 12 => 0xfffff8400019daf180f89dfbf8410400000fff3d0000007fffc639cc78c219da31bef95bdaf5befb
  | 2, 13 => 0xffd8cffec2a5a40a4738fff80fffc0f8380f81c000000e4104fffff5b8c2fffff180f84200040000
  | 2, 14 => 0xa5bffa47fffffbffffff4218c438c20000007e072004020000ffffffffffa5a5384104fffffdffff
  | 2, 15 => 0xa5a53a0138fffffffff8b9fefbbffb002530013dfffffa0138fffff07e075a7ff5b9ff581a0580c0
  | 3, 0 => 0xfa7ecfb9fafe3e0ff9f8ffffffffff5a4005b800ffc00c7800fffefffffbc63ffc79ffde7bcdf9c6
  | 3, 1 => 0xfffffe7fffffdacffec2ffbffffffffffff001ff0000038639e5bd3e47fdffffffff3dfffffffefb
  | 3, 2 => 0xc0000c00008020080100fda53fc73dffffffffc60601004004ffffcffffe39fff387ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 407 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 407 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 407 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 407 then wireAt i else 0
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
  | 4 => 3
  | 5 => 44
  | 6 => 125
  | 7 => 92
  | 8 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x435564f433da807d0fa4e093
  | 5, 0 => 0xf16a8c5fea973885d0228659ca30bf49c7760b6fc45034fcb73f52c2a82065a9a81f89e1a35b58f598e2481c964a76bb8f95319484eb354f7fee655c7f050fc860a736505c938ced54a56f364f0a6ffd4de6ed854a857cc44663c25f3e08ee0d3a5c4be039031d173584bb463539497033049f332d4b69a62986892f28e3088c27d792672765640521183c781f532a3213d4f10c13c6ec39111e96f60bc8888d0b54da290470dbe002faf4c302521e6b
  | 6, 0 => 0x4717e5ee45eb319d448280fb445d32144388f4984323f83b3ebf5c103e51fe3b3da13db43c394efb3c153f903bcc4b8e3bb15ba639b4cbbf39a255f5395f96ae34bd92e33459aef9340c055d332ee49d32f007482fb51ea42d1319052cfd4cb22c25485b2bac739c2b694f542ae33e8926c8b8692629066925eb7b9e2506b08623b511322014b8841f601c511ee268961e586d1a1db48e521daf03d9185e1bcc179538641783d36c1658ec5615eebda815459a9614f531450ff5bd8c0f84eaa20f0a2ca10e86e90d0c12d1f90bfaaf8c0bddc42c0b099d750977ca58071ebcc606a5dad805eb79380330b3530306fda901766d8100f8abef00e61c050010041b
  | 6, 1 => 0xfba0428cf5f4fc2af56a71faef8bcdfbee12c54dec6f887be85bc3b8e47e070fdcc9e4eed35eb637d2e04dfdd03db7cacfba4a1cca2c216cc4374b3ac2d474bfbf4fdb04bde10f89b34b2de9b2a00218afd73875adcd0863ab3a3f82aa32904ba3e292d5a2dae39e9ed629319e9842f79c224ca49b1a9d6d9322de048bcb31578a7a9a9d82843189819b4b0878b9448076ec0367744fee3074391d8f73b23fea6ff442ca69f194fb69904ec96821124f657ed89b64ef0a7e648f1ab162d8cb5d5f8a69be5ef5b1065e09049a5d376e045745e0fb54306802539a73d9533ce85752065b974e944b3c4c42c72c4bd5d50447840298
  | 7, 0 => 0x82843189778709f075a3370771cce6396f1f7e7a6a75398c69904ec9694152886724e6de61279f2a5eec2d245d017f515cc71c915bcd8fcd59bf3e1355e7a0d6538ed0be526f455b4e31041e4cfebf194c6505a34c2e2f4148f3469d479295b946d95771443331984298d5fc40fd5c893fe16c1f3f1911403cf2ea2c3c394efb3bbd9fd83b41294f3889bf723746e7ae358f846f31b30d7c2e33593e2d6782ad2aa95048280c081525029ba3241a19e722f2b3902232fccd1c91f0b51b9b06e3195708111658ec5614c25be7131d3b54122bc8a9100a04a90f52f7e70dbed9ef0db3a33c0b8bbf6b08b257fc05a02dba0499b2c10346c6ec0306fda900f8abef
  | 7, 1 => 0xf56a71faf2feec90ee12c54de6527f1cdb30089cdabcacbbda5e734eca94fea2c169a7a0c08ae272c0701b3dba11faf3b40748eeacd99b96a10a5eb9a0e187959cee05e09bea8a5f9bca851894ffe11f94dbd1b49492ddb29291ef9690943691902d5b0c8d8425078b1d15ca8a7a9a9d
  | 8, 0 => 0xa0e187954e31041e46d9577119570811
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x640c0200c00806a2006008034040300
  | 5, 0 => 0x2188690000008040800004008040000450c0200000086010000150300800000b21840000400402000018040100001503008000080080400004300a2000018040100000c010080000681884000030040200001804010000008300800002010040000340402000020020100001001008000003218400002004020000080401000010c41480000200184000010080200001a0601000004020080000202184000040040200
  | 5, 1 => 0x218869000010c434800000021820000100c0200001804010000004200800000400840000430022000018020100000800308000040080400000200c200
  | 6, 0 => 0x40080000000084000000200200000010c10000000400800000000000000000802000000002100000006008000000028400000000000000000401000000000000000801008000080080400000000000000000070800000010040000000000000030080200000000000000000300400008008040000000061000000000000000000000000000000000000000000000000000000000000000000600804000000012100
  | 6, 1 => 0x200800000003840000001802000000080100001006010000000018400000001c2000000002100000000000000000000000000002420000000061000000068080000000000000000218200000000e100000000908000000340400000000c2000000000000000804010000080100800000008020000000121000000086080000004004000000100200000010c10000000000000000000000000002182000000040100
  | 6, 2 => 0x4080000c020080000601004000000000000000000000000000008400000000000000001001000000000000000000284000000000000000000000000000000000000000000000000142000040040200000000108000040200800000001c20000000d0100000000000000000000000002010040000000021000000000000000003004000000000000000008010000000000000000030040000000000000040040200
  | 6, 3 => 0x61000000000000000000000000000000000000000000000000000000010c43480000001802000000000000000008608000000400400000000c200000000000000000010800000000000000000042000000080100000000000000000000000000000420000000d01000000080080000000404000000010200000001010000000040800000000000000000000000000010100
  | 7, 0 => 0x400400000000000000000c01000000000000000000284000000080200000000e1000000001080000000000000000000000000000e10000000010800000000000000000000000000002100000000000000000000000000000c2000000000000000000000000000200400000000000000001001000000009080000000284000000100200000000000000000030800000000000000000000000000000000
  | 7, 1 => 0x300400000000420000000000000000000000000000000000000000000000000a100000000000000000340400000000000000000000000000060080000000000000000000000000000000000000070800000000000000000000000000000000000000000000000100400000008020000000000000000000000000000000000000200200000000000000000000000000000000000000000000000000000
  | 7, 2 => 0x400400000000000000000000000000040080000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000184000000004200000000000000000090800000001840000000000000000000000000000000000000048400000001c2000000000000
  | 8, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 278 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 272 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 278 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272)))))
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 893 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 880 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 893 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))))))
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 438 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 438 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 26 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 26 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffffffffffff0000000000000000, 11, 75)] (by decide +kernel) (by decide +kernel) low_63

def target (x : Fin 7 → Bool) : Bool := (116138527530647257171884855424687505279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95469__k11_aux

theorem PEqualNP.Outside.V_meta_95469__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116138527530647257171884855424687505279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116138527530647257171884855424687505279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95469__k11_aux.upper, PEqualNP.Outside.V_meta_95469__k11_aux.lower⟩
