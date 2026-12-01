import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102212__k11_aux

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

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffc000cc00c000f000000000000000ffffc000cc00c000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffeaaacc00c000f000000000000000ffffeaaacc00c000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (26, 90), (28, 60), (30, 62), (30, 94), (44, 60), (46, 62), (46, 110), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (70, 78), (74, 78), (74, 90), (76, 78), (80, 112), (82, 90), (82, 114), (84, 116), (86, 94), (86, 118), (88, 90), (88, 120), (92, 94), (92, 124), (96, 112), (98, 114), (100, 116), (102, 110), (102, 118), (104, 120), (106, 110), (106, 122), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 26, 28, 30, 30, 44, 46, 46, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 70, 74, 74, 76, 80, 82, 82, 84, 86, 86, 88, 88, 92, 92, 96, 98, 100, 102, 102, 104, 106, 106, 108, 108]
def r2sG : List Nat := [78, 90, 60, 62, 94, 60, 62, 110, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 78, 78, 90, 78, 112, 90, 114, 116, 94, 118, 90, 120, 94, 124, 112, 114, 116, 110, 118, 120, 110, 122, 110, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [94790436666480, 59503924899900]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000fff8000ffc3ff1ef83c0ef03ff1cce243cfd368367ccb6ffffffc0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffead0fffb2b7ffd3ff7efa3d2ff53ff5cce2d7cfd76976fccb6ffffffeab93
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (26, 90), (27, 91), (28, 60), (29, 61), (30, 62), (30, 94), (31, 63), (31, 95), (33, 97), (35, 99), (37, 101), (39, 103), (41, 105), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (65, 97), (67, 99), (69, 101), (70, 78), (71, 79), (71, 103), (73, 105), (74, 78), (74, 90), (75, 79), (75, 91), (75, 107), (76, 78), (77, 79), (77, 109), (80, 112), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 116), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 90), (88, 120), (89, 91), (89, 121), (92, 94), (92, 124), (93, 95), (93, 125), (96, 97), (96, 112), (98, 99), (98, 114), (100, 101), (100, 116), (102, 103), (102, 110), (102, 118), (104, 105), (104, 120), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 15, 26, 27, 28, 29, 30, 30, 31, 31, 33, 35, 37, 39, 41, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 65, 67, 69, 70, 71, 71, 73, 74, 74, 75, 75, 75, 76, 77, 77, 80, 81, 82, 82, 83, 83, 84, 85, 86, 86, 87, 87, 88, 88, 89, 89, 92, 92, 93, 93, 96, 96, 98, 98, 100, 100, 102, 102, 102, 104, 104, 106, 106, 106, 108, 108, 108]
def r2sG : List Nat := [78, 79, 90, 91, 60, 61, 62, 94, 63, 95, 97, 99, 101, 103, 105, 107, 60, 61, 109, 62, 110, 63, 111, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 97, 99, 101, 78, 79, 103, 105, 78, 90, 79, 91, 107, 78, 79, 109, 112, 113, 90, 114, 91, 115, 116, 117, 94, 118, 95, 119, 90, 120, 91, 121, 94, 124, 95, 125, 97, 112, 99, 114, 101, 116, 103, 110, 118, 105, 120, 107, 110, 122, 109, 110, 124]
def mpG : Nat := 0x7fffffffffffffffffffffff
def pool6G : List Nat := [65074313711164, 58674072407664, 112382906818928, 82597509882190, 59503941738812, 82864621108314, 95911841390938, 78267715108193, 102509247881532, 116905979044208, 82597511838798, 82597309725786, 60607748272188, 118985195417660, 95791582438222, 63970507181884, 96031700246881, 51811454705980, 65005794783292, 49877979451233, 78268115742798, 65108673449532, 119001451356536, 96031698996833, 62866700521020, 94687775777102, 65074833027132, 91513393462640, 82838750650714, 82838750654554, 65005593456700, 82837960945754, 58675012985148, 49877979388513]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 10
  | 5 => 125
  | 6 => 918
  | 7 => 2933
  | 8 => 1462
  | 9 => 63
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfaf58462f5c7d90be3eb09259a1ce5429663631b8f9b089678952e9a59bdbd6f549012181374a0d9
  | 5, 0 => 0x8e73595a884d6f3b87c5e61e8744236a8729aca6869cf0188224939b803aa16c7fb5094e7c9689747c07aa667afeece37a7f831772c1ac7771c29b3171b191516eaf2bfd6d73aa53698da5ab68f3e05163f9aeca61f95da05f1578635e617ad85b0f1cd659e378935987850c576c335b54e04c0454b2aea152f4af855241da215113cb5450c872054ee38c644d1aaa544b58acff46be71f1463425cc45a349c643f0def743305a8d3b6af2173707ee073500945f32a6e67e2abca27b29c0c5dd2985362e1f8bc5991f60ab541e03f5da1cdedc47163ded4c1427b64011fbbb1011a2679d0c4bb1370475adab0337d9590331249301d861ef00ec8d18004d3f56
  | 5, 1 => 0xff0bf343fd9dc031fd8a4465fc9e3b22fc5f09f1f9a666f1f94241c5f67e80e5f5ea7594f5577066f4605a67f2c2f4caf15454aded3b9267ecfd6ae5e9973b3ce76becbfe6e58557e5652925e500e028e21b1687d5b1f3ead4840999d309f445d2b4151cd20e6cd1d189e584cd77650acbe4fa97c46ba21cc294750bbf1ba005be973381bd29b3e5b854e1a5b4f84893b2f4406fb1661f8eb10a132eafca9d3caf90ab12ad875b6daac6d7a1aaae94c7a9952193a990044da46fa04ca3e3d8b1a2e796b9a110b3eea091ef339ec20b589dd602159dabd03a9d286645970537d991985268916f1f8b90d27d948fdd03058fd4d632
  | 6, 0 => 0x15ae576d1511e10714f2e7dd14952d9b1488676d1486977c14820ea513c775f0133958aa12b3e27b1279e80e126a673f11cc76e711bd64af115133410fa9a8ee0eb849350e6766730e4f15d20dfdc9e40d5cba8b0cd2ad980c449e520b6fcb420b6927190acb36360aca6ca00ac95fb70a57333709e09226095f087e094245bb0937515f090b099508d0c58a0863b3ff07179c1a06d2705e06af9b8e060162c505e860f205730ba20557f08405394c1f047c4d100425aabe03eb20ac038c6f5b02cde62a02a0199402340da3021bf887020acc9701e5ae7c01c6b5520186902f0184a1b90124ae0b00f0705d00dbd49c00d3bc6e00c1362200bf430d0069f1ef
  | 6, 1 => 0x27a3e16a277a1cc4276f8ae727613988274de056270d9af62678fe5e25f9d85725d76b172554cb7b251540ed24f8a97224f74fc12495a00a2492db05241532f923be073f239069dc23856868230de6e3227cdd782237b19521ecd5af21b7d72221945af4212b1e6e21288bc01febdaa21fddd4ba1fcc95c11fa62d401f1dea851eed83211e45a0e91db2516b1d8a18d41d7b666a1c478a001c465ea61c106c0a1bf8658f1b7000191afaa6071af274f11a892e081a562b2919f6e21c19be66e218fe1a4818e64dc918aa20c118643f09184ab14017f6bf5a17c6360317bbe1921776efc3175ee7b81732883316f607c916e2b16716dc6ffc16acae3815cb6767
  | 6, 2 => 0x3929f317387a67f2386e5ce6380dcb7f37ea9a4a37e1ea7f37dbcef537ccc28937b2460c37aecd14379b993737161a5c3701c371368c5a8d3671aff436382c0034e409ad3485aa1234431617342c55b934024ad933d54e6433a48887337245d0336763433339bb6432de056a32b83d01322e71ef322d218631fe715f31d3f42d31d060b5319ed997318e6c2130f8c67e30d6b87e30b5568d30b380b32fa987072f5690562ef9eb742e9800da2e5af42d2e447f692e29a81d2db2f07e2da90bdd2d8103c92d1031822cc470a82ca4b8d92c9b5c252c14dabd2c0753bf2bbda8712bb455822a55086c29ebc1f529c851fd29001aec28ef72ff28a8250f289b413a
  | 6, 3 => 0x48d11f9b48b8565648b0456e489c325f48881581487d011348761d8b47e93c5c46f2d3d246eba7dc46c422c946b4fbfd46aeeb37463425cc462baa9b460cd86a4606c09b458ef2624461b107442f1a904416949943fae66243c694e443b6aa20439162164321c6324317e3274220107b411f5d97411f507140faaca440f291f640a38dfa40a0566c409fb449406b1781402b5c93402333ce3f8ded173f83c2793e6ee3d23e6d54463e55655c3e2c02e03e18fce23dec4bdf3dd9e87f3db163a03d59a9933cf6f4e03cb17ee43bf33cf83be101923b87ae1f3b305d4b3a9caae63a72b2fb3a39cd813a20fb0f39fe346c39f035cf39d3bc68396ce822392d6425
  | 6, 4 => 0x5c8b90e75c7a3dcb5c5a29585c27183c5bbe0abb5b8852da5b7ed7c45b1dbef95b0f1cd65a7e06c25a42e12259929ca0594311d45912eafc591270ca591261c858f5e64958d62ae358c4cf8958af886358a63bc357deb81c57d8c64657bc2c57579995155788cf08572b2a7656d0729256a83b6c563a7e6855fa477b55f7757a54e4f3f254c2e86d54b6a1b95473df6053de97fc53b5d43d53a60c5f5344a9ed5336c1965332607451d1ebea50dc68d6501591da500f70394f9ae58b4f4db5bd4f4b97374e856d204d11eb334d0331b24c9785b74be147f04b6d34be4ae8ad714a722e714a219f0049dfc73649af63b249919deb497d53b549710c1b4945f1d6
  | 6, 5 => 0x6f6faa6e6f6609b36f2225136f0b996a6f04712a6dd625796dbf22546d987fa46d376ba76d3646346cac53176c7441bd6b3c9a976b3802946aece4e86ace7dd16a8133516a102b786a02c2cd68a9029368a8cb3367bc39d9665c32d266202a50661f824865f83b1565eeb88d659cfbd36578b95865332eed65296ace64cb721664c99bd2645bafdc644046596425a81963e55c4463b935cc63770491637507aa625d20d1624724766228cb12617d9af46060114a604cdac65fb038cf5fa40da95f6839fa5f67020f5f4d35705f37f5585f20eae75ee5dae15ebabe405e954b935e72647d5e0cd01e5e0673935dda439a5d31513a5cd92fe75cce53255cc451b7
  | 6, 6 => 0x836b2d9e833a484b82dc5e9981f8efbb81bebe2b812efffb80f50a1c803246517fc6f6717f54d1e87eeaaf787ec592867ea27e177e6e664d7e6629c17de305bd7de191a77d5803057cfb40037cd9f6077c92dc6b7c6b488c7c5316f07c4178027c2d66217bea158a7ba544237b7729117b3ce4de7af5de7e7aadb88779cd74b179be9cbf793e80fe7923f4497906935b78c8d2e6789afcba7845aabd7819676b777b720277672ddd76e90c5276e0827276bb3dac766e88ec75e2df4975ab1f43752128087510fa67750f156674f86a3573964e767336413b730803d572fee9d372dcb15572571e78720a766e714cac3770196c4e7013aba37009635a6fa7dfea
  | 6, 7 => 0x944514f193b109d493590912934267df92f328fc92e8a074925ca03291cd8b63915ae76e910c389590f88c0290a0942490952a70907e80cf8fe11c538fd583a48fceb36c8f9cb5398f9bd6888f1f732e8ec1e8e08e427e658ddef54c8dd0b7ad8d74eebc8d10cdca8d0997eb8cf978fa8cdb9e198caaba7e8c70764b8c289b3f8befd71f8bd1ffd18b84ab528b72df238b3372418b012f8a8a7fb9ec8a18720a89f7d1be89f33c3d8969b73a8956d8cc89485fe8893a5a00890e09fe88c4b2de8840ee12883222bd881964c28811384587dc5ec087d5cdfa86b4123185c92c2a8595328a858214c6857ba2da855c170e84f4635884a98f0c845d9c6c83f0259f
  | 6, 8 => 0xa52699f1a50ae12da4e43365a4416bbaa440311ea3cf3841a39652c7a38cea23a359ab5da2e796b9a2c7f492a289e96ba2792b4da2599b23a2283750a1f8fd15a171b1d1a16eb0f0a10f204ba038174ba01c54489f6a81ce9f430d359f2836289f10b2649f06af359ec737289e6ae5b19d8eb8249d7b12599d6c7fa69ccecb169ca6f2f99c4c29e19c3a607e9b96d7d39b468ff39b1c9c839a58c5f79a0784c199370190992c03d499259f9c98d354db98c57d1398bf734198bdbe7598ae475198aa92bf9876c6499860d00a97e969329762bdc79700e68196f9a2f7965048c595f7e16b95679b99955444e9951fdce394f95d41949ef855949796e89473793f
  | 6, 9 => 0xb896f78ab83ef91db8114c45b7da9ad5b7cc067ab74b5fc3b734922db661ce22b649a7fab5c34092b590fddbb559774db4dffc9cb46417d7b44532b7b430dc2ab419c3a3b3a25d56b36cc8c7b36580bab2779262b23482a6b1c02771b1ab2ca0b169cf96b14341cfb111f61fb0562649b02fa124afed39c5aea17ebfae9bd81fae94817eae5f5c4cae585587ae3c6163ae15eecaadf4fb33ad101839aca7f892ac51d227abbd3e94ab419a5aaaefd9a5aa77a414aa35ff49aa1e1788aa000263a9f3d39ba98f42a9a806d3b1a7edf324a7820168a7758228a76267dba72cd026a6a70968a69f965fa698750da693e75ba6922504a6293863a56705e8a54fc23e
  | 6, 10 => 0xc9ce824dc9a1812ac9a12d9cc9984b1ac9439cb4c94284afc8a751dac867bfcfc8425451c83afda7c831e6dbc7c16fc3c7bd81a5c736d63ac6f4f36dc6d2baefc6b51fbbc6782cb2c635b6e2c50810aec4c830cfc405e489c3fb67fac3c30b92c38f1bd3c33e15a2c2f46d7cc2f0e5d4c2b52095c294fbe9c2816ed9c27e78b9c18e893ec13b3d62c11ed75ac0f0ab69c0ea7e5bc07b6d12c067cfb8c01f2421c00b2be9c001035dbf92edb9bf2e0c2ebe6c0602bdf8c20abd33e8c4bd0666c3bcf37b82bcc1cb95bc8bb8d4bc577e96bbdb2620bb9ec7a7bad05afcbab7c416ba93c345ba896c2bba2c838ab9fbcf51b9c24987b96108cfb946b902b8fecb95
  | 6, 11 => 0xdb052bc1daeb2d0cdac790c0dab43414d975f194d90247a4d8ef2a9dd860f670d8594c43d76ca1efd755e02bd7478246d741f93bd72da9c9d71ba79ad6f95bebd6e1a078d63167d1d5ffd130d5f02a92d5a8caf8d5918f78d50d1557d50c726bd4c3268dd4ac1e23d493db49d4937518d44a7643d3a1ee62d357d6bcd3144097d30bbb20d23d34a7d20e6cd1d1d519e2d1d4349dd12d4ba0d0236fbbcfd293a9cfb8b818cf9f976fcf8ef8eccf1baa75ced7c643cebdc6aace3f13f1ce180f3dce050d25ce02369dcd130271cccd6c8accccdd3bccb591dfcc8d4454cc761ce2cbfe7f41cbdd043fcbc1d730cb78c11acb59c6cecb2388e8cab14746ca491bc8
  | 6, 12 => 0xeae954c3ead5c886eace9d9feaac4334ea8212b6ea5198daea1f7193ea08e68eea03c2e0e913a929e900e687e8bb754ae87c7a03e866a55de866021ce85caba3e824142ae7c2af07e7ac0757e76becbfe704dad0e6a69c8de68a1328e6728f18e63e1187e630eb4ce62a4ff5e61308c1e5fc3eaae582e842e51ba887e508611de49e8dcee4732498e469d788e4547855e3c38a0ee387fa5fe34d3208e3157cc8e3007142e2aae3c7e27839b0e2571764e20b11f1e106d764e0d9764be0a272b6e05d2cebe0459198e03518a5df68e9fddf4548b4df43ad0bdeca5c6dde2ebbd3dde945d7dd5f1ebfdd5876b7dcce9c50dcc450f7dc5b6f19dbcbd794dbb37714
  | 6, 13 => 0xfaec67d9facd380efa8ebc6cfa4a2763fa073907f9cca946f9b65f74f9a0d69cf9871a24f95dc6ccf91c27fff918602af914e20cf9009b8bf8f93a7ff862f169f84cf3f4f7bbaab0f74454a3f7313fc6f626d6d5f5d78a13f5ccfb91f554f926f5059b1cf50448def497bf82f490ecd5f48ff787f45db4d0f3c7877bf39412edf37dade0f3284a41f1cf5330f1b1f28af185ecf7f184c1bef1628940f10ab238f062199beff5a222efe6a16cefbcdef0ef67062cef069d33eeb89c54ee6b1b96ee50e89eee3e668fed8394b7ed50f263ed040e66ecf4126decddf922ecc96334eca9aaafec96cd91ec79bb8dec45317dec41a986eb90139deb7e54aeeb5a1c73
  | 6, 14 => 0xffe8bc53ffce1dbbffb3482effadbfc1ffa8507cff64e739ff20719bfed3f6a6feb0d464fe69182dfe54a98bfd966c54fd8f7035fcef3ac7fcc3a50afc4fae42fc1c3412fbf3b353fbcc7a57fb8af428fb6f2c06fb4d8622
  | 7, 0 => 0x625404d061fa53005f4b6be05f3d59705d95f5205c9aa8f05adbcb605a2884c059368410587632c056c0a58056a15c8054191a1053a8d8705382aab0508f76c04d04f7504c9cdcd04c274a204b784ae04999e05048b09aa044817e303d1490503ac647f03ab2eb5039d8bc803688d650342b74203037fac02d6b59702cd2a1102c36ffb02b3099f02af43b602a5da07029cf2ff02884e510285c8da02451e7e02364a080217769f01fe7fba01dfc60501db182601d9bbc601c0a2e70195f83c016e37730162624001520e140149ad360124ae0b01092b8800e3454100dc2c9a00d8554d00c6e6fa00bd337000b1af680090104f006f4674002483ea0016ae53
  | 7, 1 => 0xaef37990aec1de60ae507220ac65b250abebccd0a91bd830a6f5a300a6e173a0a61ec200a5779500a54bc5a0a4627ff0a3ba75e0a35e04f0a2be9900a16031a0a0e18860a04f8520a03363809e8b8d709d4292b09c3526309928d3a098bc15f097a66210975d7d2095079ee09380fd409339483092e377c08ff05a508d2564308a75b8a089a90f10898c72f0891d3ec08809e490877477e084aa35d08426d4b07b3f6a507b03a6b079798d6076ca8b50752c675072f7f9a072b8fbc0702ce9706eb86ba06ea8bbd06e6a5af06ce89bb069f90bd069a9c1e06931115067fba65067c257e0679547206702c4b066f95b706477c68064302cb0635cb10062a64c9
  | 7, 2 => 0x10820ec2106f59aa1062d7fb105fae6e1057d59a105286ac101631ce10042c160ffd77280ffd0bac0fd867df0fd04d310fbec3860facef040fa5401f0f7fbddb0f682ec40f544ec70f4dab8f0f00ef090efe9d130eb4685e0ea5a4eb0ea52b100ea00bde0e9bbe830e9ae28d0e6fa2b50e617db40e586b1a0e393a150e34febe0e150fb00dfd8ba00dcd9cad0da8d0900d903e330d8014360d76b13e0d69f8b30d3d499b0cebf57e0ce5b7c40cde70a10cd142340c902a490c8af2c10c7697f70c5d80320c52c6710c51f0e90c19d8830c18f2de0bfe21200be626c50bd4b01b0baad0170b5bab720b54e87e0b5267ab0b4e86960b4507a70b39e2650b37ca88
  | 7, 3 => 0x15c9631715bcb092157da31b15670eae1557faf4152e33751511e10714ea93a514ea121414e9bf2214c20e4a14be8abf14a557e014a27132149189b6148b7a5c146ac20b1467593814415da414339b25141e639313f7d32513f1825713db80c413cca60e13c0d07813a9910b13a74aa01399e5af1385109f137d159a13525e14134bd769131525f91306919e12e3be4f12e1a7ed12d65d8612a4adf7126f1d51124bebdf124b489e123acfc012373fbc122445001217d218120d0f3e11ed677b11a7f5891198a3781184775f11523d8b11513341110d860010fa400110daede310cb88ff10cb24df10c2f50510b8574d109402711092fa651090d49310856c47
  | 7, 4 => 0x1b591b101b4533881b072cbb1ae869901ae187861ad7126d1ad32a771acd78dd1abab8251a9649ed1a8af6b41a7d1fc81a7a907b19f6988819edad7f19c58f4719a37236198d37cb19832d15196005fc19593c89193520121931313f192304301919e216190d62d619011df918f5ca4718d2771918c41f8318b84a5018a1d522188ddd571874ded0182592c01823ad111815c0da17f3691517d0b1b817c643f817bf34b417a400b5179f56e0175808f01727759e17115e6916fee69616e5b9d016d9da4616d5794f16a045db16672ff0166030cc165ad6cc163d2d1716338ce7162a77ff1626f008161fbdca160187df15f90cac15e7beba15e1007b15ce4e69
  | 7, 5 => 0x20ae554020a799122095c482208cfc252086e9f0206c58242057ef31204a2fe52037593c201b7f3d2014f6c6200418631ff036351febdaa21fa1abf61f8a97fe1f88a60e1f545e271f3c79491f384a711f35f31e1efd96b61eeae19e1ec9a6f71ec5cdd51eaa42ab1e89ccb61e8773b91e54eed61e502afe1e4bb9171e2ef8a01e2b70f81df8bd821df847301de9b2d51d8e46ca1d79596f1d71e87e1d63285b1d2d173c1d1df0f71cf51ab41cd38c101cbc460c1caf01861cadccc41c9b82401c9097a41c8e841f1c8d0fad1c71e4881c5e9a9f1c5b2ca51c355ec21c1b4f211c0f84c21bf5e1041be5404a1bd7173a1bd03fd31bbca6341bb5f8361bb123a6
  | 7, 6 => 0x263428a3262854bf2604191425fbf88525d99be225d0e70c25c8bcd825ba81a225b09a14259602d125615580254d36b0253a3e042534f6d32532cca4252e773f251ff9a024e08d7224dbb8c024d2d63e24d1ae5b24b64aa324b20196249ed5922490f636248f15d7247d0fd3247402ee246cacb82457c97324547e9823f4142323ec7f8923daaaca23d66c0123977c0c238c1e28237cdf75237588cb231f235d231151c22303c0fb22f80cc922ee679722e906b422cbbd5722c9928a22bed46022901f12227764612271615e2254bfff21b89a862192358f217042062133f628212098c82116864820fa014820e0c95520d44a1520cf6a4720c57e8d20b16fa0
  | 7, 7 => 0x2a9d14172a90604b2a5c92ff2a529f2e2a2a827c2a23f4e02a12516729ffda8d29fb7a3429e3487529e0b7ed29d8b8d129ce02d529bbf25329b8cb4329930643296ceded29689b0729529a61293cc1c12931c02929118cb728f77bf628ef72ff28e7344628ba906128b48a2f28ab0abf28a985ec2899f5ac287f38ec2879f2b528727a44284e5eaf284d8d95283e128927f01d0327daf61927bd0b2627b71d7427b0a806278b7ca5277ca5ed2774b6b72773b8db277030e42757fe68274327e32738bc492724c4fa26bde4b62699e7922690bff92689abb7267881be267858ab266ee026266ebc6026668a4326653d7e265d76572647d3f2263cde682634f4c4
  | 7, 8 => 0x2f996bda2f60310a2f4f3ae72f45eb3b2f3b37e52f3605002f2ce4cc2efc0c8a2edc79862ea7b6542ea2529b2e9e47712e7a9d432e450da42e44bd4a2e2d98992e2af0ab2e17c79a2e0e63d32dfeff862df7d7e62dcef4e22dc2dfc42d964cd22d8fa4172d7306ce2d3c4e342d36a8552d0ebfc12d0125432cfc5ec32cfc46522ce16d0d2cc663a72caedf972c9b5c252c9b14692c8ec7e42c5edd722c5170532c4f33532c1954252bffecee2bf013192bbf38c12bba257a2bb31bf82bb16ccb2ba9d5592ba14e5f2b895bc02b775dd72b6bd6b12b6264c42b57f9062b41ce8e2b3f4dca2b2ee6b12b03cfe62ae907422adb17f52ada22932ac11b1e2aaf7517
  | 7, 9 => 0x34ee810e34dc0e5934dbcbf634d5f65034b1ebf234b07cb834ae4b4a347febe2347ab70e3449c641343c79b93435bb983429b5c1341521d833c5d8a833a2557d339b8194338539b5335a973e3352c39633444f003331924833278c3d3315346132f050173293c93d328181fc327dfa05327c845f32607e9c325fc724325632be3254bfcc3233e70f322ea59131e848ac31d1f65631c0736031bf4deb31a30c97318250eb313a5c54312a6a6f3124f00d30ff640830fc9c9530f8a76830ed730b30ea050630e893b330cc821c30c1874830be633530b8cf8c3096061d3065364c30166e862ffe65202ff925e82fe6a9472fce003c2fbed9f72fa77c282fa0901b
  | 7, 10 => 0x3abb8bde3a7bb9cc3a6dfa2b3a5873ea3a39cd813a277e923a15bdcf3a12801f3a04e49639f0b0df39caa02339a231d33994500d39900e23398eef7039886664397f8a9a3969f3d63960c47f395d73d2395bc27f39566fbc3935733c3927368d3904278738fddc8d38b4604b387a67f2386169bc38552e72380135dd37e546ce37a12713377e35a0377d4003373c43c537235dc336ee023836e9061036c2c61036ae235836a54b3236652eb03652973f364a8554361b784d35fff72035d2ac5935bd43ca35bd0c7535a76e1935a094a8357a787a35758123354e6d9b354007b03539ee0d3535c065352a87163524f82634fde58b34fd8f9434f621a834f5a8ff
  | 7, 11 => 0x3ff50f153fec9e6d3fd7371e3fa462ac3f9cedd33f939def3f7e665d3f61959f3f4e59103f4384b93f3526313f02dc7e3f0028873ef727893ed82e5f3e87bd2c3e8150a83e7ea2cb3e7a741d3e43a00d3e2400eb3e18fce23e1330cf3e06d4c33e02b9c43df1af803de22c653de04a3d3db5a0413da1925e3d965fef3d6d90453d6446dd3d459d153d3953f53d2edc593d0b30453cd70c963cb5178d3cabcc2d3c9cdd8f3c766e513c763adf3c5f2e903c58ab683c4fadc13c26095c3c1d7d8b3c1464d73bf33cf83be0fc763be07fe83bdd40a63bb7bdcc3b8dcaae3b801cbc3b6bad703b41eb9b3b3596cf3b0067963af7f12a3aef7cbf3adc471f3ac8ab9f
  | 7, 12 => 0x472b46ac46a7880d4640145346343317462bf69346250cd245f5b28c45ea104045cebaee4598f8e7458405e8455d472e45553f88454df6fc453e4e04452fd3f844e90a1544e4184544dfdc1d44b4b4444482dbe7446036eb444e344d443b71ab443990f343f6006e43eeb5a243ed5e4243c3903843c02be143a7e3b543a04d08439b689243544937434e2aa44345535f4331a373432d4a3a42e723a742e5da05428ebcaa428bfec14264aa9e42608009425f5adc4246cc51421ddd714213fc7641e127b141dca50e41d1236f41c1df4a41ba6c90417fc0944173eeaf4128b858411cef8640cb0ceb40b38b23406ff8b6406732c94062af31404f3bbe40438986
  | 7, 13 => 0x4cafc42b4c83a5fa4c7b214e4c7a7c9d4c6c56834c6223fa4c0fbdc54bf172314be803844be2eb4c4bd606374bd466e34bc22b444bb1fb6c4bb054c54b7097a64b6418664b5bdbda4b526d134b4903c74b49022a4b0b215c4afb42544ae8ad714ad8304c4ab3b23d4aa191504aa167104a9105ab4a77870c4a4e73654a0ee0714a07da0049fd5f1949dd75b749d394c2499967a84991c11b498c6bec498b73c24982a83a496638ed495f0b0c494aa0a14943b9a2490f5ab548eba98648d1af4748c6cb2848a6f85548a0f85a487a726248798126485aadf048471d16483e998a481884464803ee5847c2e0ae4784e9054763d51247555d4e47459269472c79c2
  | 7, 14 => 0x536a91e2533f520a533ce560532dee845302960f52f635d452e70f8f52cde0da52c8439f52bede4352b0354c529eb8125263dbb4525c07005246ebc551f84f4f51d60f3151bd311251b27c0b519b33e6516161f9515f6346512140b0510786b5509c515d508f844a508cb81250458296504068655025c54b50216f3b500991ba4fdc9dd44fd24aa64f9b58fd4f902fbe4f794c924f56b0d64f475a144f3dc68f4f3155844f2f8ef04f29e0d14f2366ae4edfaee24eddeff44ed921a54ec9c2a14e95a0e14e944edb4e663a524e0cadc64e04f6154dec75334deb8f024daf738d4da34dc14d9065bf4d65dc454d5727714d00fea84ce3b64c4cdeec904cbf4ce2
  | 7, 15 => 0x58c9fb5958b6388d585f81d55852ae15584142ca5829c5eb58261b235821f3d6581f7268581dde97580a6fc657fe302e57eebc4c57b36da45790f39457896fd0577cac4657628f555756bf3657497ff5571ac8f057105f8756cf2e8f56b5173b56b3e7e056b3893556a9b72a567f2d785672e87f566cd1dc560b054655e5f96d55d28c7355999c045596417f5584b28755681191556324d5555b6abc55440f99553a35f454ff352254f0ea9854eb3cb654c5c3a1549851f05476faa35462dc16544f6d305442c4755428944e5410e65d54101a5e54096d6653fe502253e2c52953de97fc53da855c53d69f4a53b74a9a53a9b55e53990b0a53877f1853874a47
  | 7, 16 => 0x5dfd2e695dfc1d035ddd122b5dd98a345dd1ec855dab64d65d9fa41b5d81b6995d448e255d41aa925d2a089a5d2251fb5d2039a05cf5910d5cb7b4485c96a4085c8581a55c75eba05c6f7e7f5c6f06355c5f392f5c4483305c4423e25c2afb815c2887bf5c13b8715c09abb45bffbba95bf9ce315bf685265bee89055beaa7ec5bd7019d5bc1c96e5ba47d135b8875b95b72c7095b5bdba75b50d13e5b4e31865b2f385c5af9d14a5ac05dc05aa9b1995a9e3d925a9269665a659f515a3f1ea55a25d2055a1bbdbb59fde2ca59e6eac659cbb91359b96e7759a76ea159a764375991bd9f5991b0c859775ad4595d7527595a8fb5593432a1593190ac58d0f778
  | 7, 17 => 0x63ad1c9063a8c23d637cb3906370652b63522ea46351347a6322d02c630f3999630a18df62f609ef62e1516562d1bbfe62c30789629bae856279d8166252273e624cbc896236c44d6220231a620cfb8261c56d4a61c4ca0961b8fef361b2090b61a38306612176f46119da72610723526105ed1760f4fd0160b4ef9f60b1a4a160ad96c660ab469e60989c8260927ba8608021b66073d743602730d0601628c45fe8db155fd6dc105fd6473d5fd157055f8d5de55f80e1005f7e4f5f5f57bf115f4ccf1d5f24a6265ef28c9d5eec8e9d5ee1b02f5ec9c80b5ec9502f5ec75b615ec6fa7f5e84028c5e7a70745e21f32a5e1458e55e1180a65e08714e5e050166
  | 7, 18 => 0x69fa57be69d17f0b6989a0f66937a9b768c9207468c8312968b92df768afb552689745af6884795d6880bd9d685f1858685d4325681828b06810f87c6810395f680d38bc6809bf0f67fe436467d1926167ba188f67a36444679e9220679d2e7c67886c836770f194673ef015670e1cb866ea559366e9484066e2dce066c882a0669d7bca665c32d2662be2156604f7c46602d4796602c52a66028f3c65f834e665e1950165a550f965a3f96a65a07173659035e765774867656adec9655879f06526cf0a64e7d4c564e4a61b647e4f74646eaf97645d12ab6458954e644556d464320024641f1403640b0b2163f9c22763f6989a63e7f16763e67dd563d7187c
  | 7, 19 => 0x703d20ac70196c4e7000a1446feafa706fcc1afd6f2750e36f0d31046ed9ebf36e93a4626e7d88a06e7d7d3d6e6c0d696e6463096e37b2066e295eb96e10a14a6def1a866dee6d9f6de78ef06dd475796dc9ac696dbf22546da50fba6da4f2636d5cf94d6d3548756cfe579d6cf2dada6cf2899a6ce793366ce583776caaddd26c89386a6c8448876c6c735f6c4a3ae16c3955c36c38bf4e6c269d1a6c0ef7276bdbbe3f6bc734426ba53ddb6b9f19b56b9178b06b7f01cc6b68de716b606f4e6b56f87a6b3c4b4b6b34f9f16b181bb96b12ba756b04a4196af397156ac05b686a9942516a77f3216a7398016a714c586a5d6d8d6a4401476a31dc946a09992e
  | 7, 20 => 0x758b4a9b756fe03f7567283f7542fefd75220ce474ffc07c74fe44c97477b381746f70fc744e17f4744b2fc67420d8ed740f871773fad5ba73ed845973c50db873b93c3b73a2ad457397b7297395e601737a66e673728860736600f47321822a731e70dd731dec5973199b927318b350730a40b37300c12772fee9d372fb49e772f059f372b66a12729972dc7279e442726aa55e7265fc27725cb80172562a0c722e46e572226be5721be5d971f0a60171ee1d6671b92228719899b97187a63771809d01716ac3be7145a06f7137565e7118d4417105f28b70ff8aad70e818fb70b89b57709b34bc70988420709007b3708e35dd708c04e0705a60a270509656
  | 7, 21 => 0x7bf5e21c7be6b32d7bdf791c7bd4fcb57bc7bc8f7b92d5907b8b765a7b87862a7b6994847b694c667b6057077b4e07a07b2665c67b2246947b205a2c7af6e92c7ae5581c7acfa6757aad0ea97aa2ea437a9af9cf7a94adbc7a7d51517a4dbe1a7a280e4579f6d08479f31e1879cd94e079bc33b479a807f87994591679802c0d79478440792b006d791ad33d790c87ae78fac20b78c4a3f878af36c178975718788830f178804a33786cfde4786ac26e78683396785501427843119678273e6277f5cd54779190027791050e77848f7c776d562d7713c9a176f2570576e90c52769aab27768628ac7664c19b7654765276402316762e75cc75b65fd375ae762f
  | 7, 22 => 0x81f1649781ee2d0a815d7e598159c9f08141899c8139b63e812d36fe8117643681123de180d89b0680b0623380980f6f8094519480761e00804fcc118031dae580295af180174aec7fefb15a7fcc1aaf7f7740317f6643967f1ebabe7f16c98d7f0d5c5f7f03fa247ef0b9af7ebd748f7ea82eef7e92f75d7e8f65687e8830077e87909e7e69d7817e36f1407e2b6b0d7e0913087e01dd267dfe23147dda7ac37dc3de7e7dbea5f77dadb6747d9d1b4f7d96e0037d7f39fa7d78da657d723cb97d595e407d58310d7d4e079d7d475ee27d29f06f7d2177ed7d0107c77cfc958b7cf3aa057ceb1ffd7caee35a7c8e66227c674eb07c6316e47c4de4f57c0f3f08
  | 7, 23 => 0x8645f2558644defa860986fd85fcbcd385c8c0fd85ab29b3857a9b80856d995c85325e8685264d1984f56da284f4635884f1a8d884c7ef0684bc4dc284b54a5f84a63bd98496e31e8494ef1284948c63848f9194847892e484634d4484554d6184518e92844e15b284373288842f58ea842ce8478429fe2384289c5e84219e82841b1ca48411c8bc83e2b03383d5cc5e83d55b4e83bdb7d783b5fb2483b3d10983af9dc38395fa1283901014836a57f883631c4283420aeb83134f6282f8317e82d8d87082c7909582bdd06b82af60f182aa160b829bc4ac828dfe7f8269d1828266625e82649a208251b4528250d81882483f6782433bf5823ec0d782184463
  | 7, 24 => 0x8bd3b9018bd1ffd18bbf66068bb145458b34b7658b3372418b313f378b012f8a8af201d28aac553d8aa6c8a88a89fb078a55d2268a11c34589fc154189b5f81089b3c79a89957f51898c180c8989542b8973e9a489717e80896d434e8959ec9e891d3bda890a3ec5890870db88dc4f8288db1f0e88d0d83988bb8eed88a004c2889e29b888856b3a8861bad68822531b88100a5d880cee8687ef607b87e6404787df43fd87bd0df287b2204c87a8c8a6875cc5a7875bae168746381b872f0a31871697bc86ef078086e9adc286d2dcde86be766986b8561086a9c1b586a6bff68698f625868e9052868ac88b86815118867a5c8e86798d9d8666cfee864f6fe9
  | 7, 25 => 0x901c17b59004c8ca8ffa59268ff1716e8fcb74758f9cdb348f9cb5398f7116658f4736618f212ce38f0fd9888f0d1f5a8ec5d16a8ebddac68eaee2548e73314b8e70a8f48e51afca8e4a8ecf8e441ff08e1d882c8e1bccad8e112fb38df3f5888df2c8258ded54008deb1aab8de891008de4625f8dde53a18dc931fe8dc0fb368db6e1138da15e9c8d8cb23a8d7cb7618d711fb68d67acaa8d5a4e2c8d5a122c8d4c72af8d44168d8d391bff8d38fc838d32f1478d31ab898d2b7cd68d2739828d1a424e8d0e7f518d0962348cd964bb8c70764b8c6ed1b08c5bedf68c54985a8c3351a28c1c911a8c0e11948befe1b18bee0bd78be421fe8bdc157f8bd8affb
  | 7, 26 => 0x965daa899659883f95d7360a95c3dd109592daf69575994b95738f3a95607155955aa24e95567c7d9555e7ed955296eb95100f30950e478c94cd206b947d2523944ae957941a97b69414be2693ff3e4593e5cbe993e0da4193da54a193b4f316939971f6939290c4938aa135937bc7e493646bf09360c8a5934059459305119f92f328fc92cbdb9a92addc8092a0c6cd928f3749928e11b5927431399254013c92165aca9205fc0f91eef7d391d10b0191c5556f91a1805b919a97cf91945fd99181ceca9172b72491519451913fc5b2913362cd911b07129117501e9113a2ba9110daea90fc68cc90faa97290dcb83e9066cae39058f42f9033c7bb9021a2cd
  | 7, 27 => 0x9ae143e99ad295079ac7f5119a9a9c9d9a8db0ae9a80d1d29a74c3bf9a71029c9a5d01ff9a5a1d339a552cae9a53094c9a3e72399a1ae87b9a1675e099f2fabf99ed0e1c99dda66a99d39a8b99c2e0bf99a96ef699a7df6a999572f6998ff0809987e4d79980fa6c993a63059926d703991473a39907b8ee98f4315a98eb587898d5e95c98bf734198ae4751989434b79886f9ef987f3c65987ee8d7985fd8989831800498203fea981c1dba97f1a08897ec0a0897e19724979656a29762bdc797457b0a973c8cc797258909971b8fdd971b8cb69708ce5c96ec295d96d95f6596c9241496be1b9996b6da38969f2afe96908a20966ae86f9661c83b965f42d8
  | 7, 28 => 0x9f73db939f5f43ea9f473ef19f4083149f3571869f2dd7079f1a8dee9f0120089ef5815a9ef135449eddb0b79edafe179eb28dda9eb04ee49ea443139e9673539e7e74ea9e7d52aa9e5c51569e5a14da9e57715f9e5494c79e522e459e4b06549e3937269e1e2fe69df5cf459dede79d9dbfc3e49d94ea5e9d65f69e9d59fc909d5752709d4c36309d2c109c9d1ccf2c9d1992669d1829b39d020e569cf5ca789cc42ee09ca7fd439ca0039b9c76cb349c6c5b109c59db959c542b6c9c3537c89c1267809c115c8e9befbcf09bdba5659bab27c59ba8a2929b7fba939b69b2ca9b680f909b65e7b79b53d81d9b1fd6049b0e5f319b02a3d69aff38ec9afabf3e
  | 7, 29 => 0xa5e05e28a5b70c88a5b63417a541e7aea53e5d47a5285e4ba5131d6fa50d1fa2a500c3e0a4e9eed6a4dd8c6ba4d55030a4cde5cda4b7ded9a4711767a46037bda454e127a40baabfa400d09ea3ff56f5a3f4557ba3ead092a3d75291a3c6529da36da1b9a323c780a314a13ba3120dc9a30fcefea2ff69a9a2feb719a2e7a993a2d4b0bba2d128c4a2c6791ca23591f7a21b967fa20951b7a1feadeda1e9765ba1dd5d1fa1c4a359a1bba7cca1b1b3b8a17cfcbda17419bfa16eb0f0a1631757a14e09a6a147638ea144e972a13bc272a1340ca8a0d8e4b1a0c97d86a0ba5741a07a6f98a03607f4a02cd5eda024f546a020cf0ba00a0aa49fc1b3f69f9ed0dc
  | 7, 30 => 0xac9d4b7eac942925ac65e7a8ac5bd2c7ac564c50ac52b293ac51d227ac2c6002ac2a84c5ac16f3faabe0428aabd1ae2faba20c32ab96218aab951a5aab8d39dcab88b128ab4a57d0ab392a54ab2b35feab1e6490ab05ec51aafa63baaac1d3c5aa91324faa5056b2aa2adcf2aa1d5a1ca991ef4fa964a337a93d9ef2a92d2baba92d13a9a91a900aa90c9d16a8d35f4ba89574a1a894feb5a881cff4a8651b91a853accfa84df81ca84c7657a84b7043a7dcc229a7d3d57ba7bcc1fba76d6ab2a76b286fa73eb1aba73cfccca736751fa71bd314a6d67604a6b712faa699e0a7a67bea5ba646a3d4a6292400a6233895a61b25eda5fac5e0a5f962d5a5f12649
  | 7, 31 => 0xb22f5b1eb2173e28b2115aa0b1e2c690b1dd2f62b1d6f7a8b1c24a7fb1aaa775b17c3b22b17be717b175098cb15c40dfb134d29fb13403f7b12b8a76b11e3baab0d2a5a4b0c05a58b0b93c27b099554eb096b845b0909555b070b436b05ddf64b05be5f4b03607c1b01f7f16b0121dedb0040d53aff6235bafbf71ebafbc9eafafb0dd90afae72acafa095e0af842c8daf7c2f46af6debc9af57bd57af4ca8e9af30a67baef18a41aee51bb2aee0abfdaec08c48aeb9cc74aeb1f0d4ae996afaae5f5c4cae42d19aae322b3fadf88a58adcf8617adc0bf04ad97e07ead89a750ad87244fad5428b2ad4d9ebcad49e388ad17eb54ad0c770ead0468fbacf9655d
  | 7, 32 => 0xb89a4bd5b875425cb86bdc5eb85cbcd7b84bc6d0b846c6edb8160f6db8016024b7f16464b7cc067ab7c8b347b7b5fe2fb7ae08a2b7abe818b7a26cdeb7a1f54db7993085b78e6097b777c4cfb764d6a4b75a353eb754e947b74b13ccb739b4d9b6f6144cb6b87180b6a0808bb678c9cab6783b91b6687e4cb6584a1db649a7fab63d3effb62bb33ab6149251b60de1c1b5f12616b5c738d6b5c72fceb5c10d88b5a4d64fb59b7a3ab55bb435b5582c3eb5504a53b54488cab50cda0bb4b86120b49bca52b48a66c7b41eef73b4098ec8b3e0c6e7b398956eb2df2d80b2de4f3db2cbb00fb2b73e45b2b0923cb2ab3aa7b288bb04b2789a5bb25f9167b24ac5ed
  | 7, 33 => 0xbf7ad17dbf3fd4d6bf3f0888bf3a9d18bf1fe768bf16cc31bf127549bee8abf7bed35d5dbeb18fb5be8be309be568689be44c167be2ad96ebe1065d6be0edd4dbdc5b450bda6d551bd816734bd7b3ee4bd67066dbd635636bd482c64bd3559e1bd18fb95bd166e26bcd86f7ebcb82618bcb499b3bc7c18cebc6a13d8bc62989dbc53f60abc2fee86bbc864ccbbc3745abbc060fabba7e2a8bba71e6fbb83c426bb77a7e4bb700a64bb3418a8bb0557aabafdfc0cbade98cdbace1b3bbabe8c3abaa2c51eba97ccefba7e2584ba3f7f97b9b3f9eeb9b383c1b9a207dcb99cedabb951b987b94cd0e8b9375b9fb9113bbdb9012b50b8e17e1bb8d0c4b4b89c9b0f
  | 7, 34 => 0xc47709d4c463f80ac45af3f8c4552337c4497720c43e23fcc42598aac4198dc8c3ec82f8c3e35657c3a53f24c39dfafbc33e8f23c33df6e4c3246cf4c31dbbbfc30144a4c2e1893ec2d18c7bc2ac51bfc2aac395c2a5a972c2938dd3c2931cfdc25b691bc25696b2c24e5a2fc244f79fc21db6f2c1ef4465c1bd966dc1baee68c18604b2c17e92afc17a63ddc1609695c15ab574c13b6b54c132c639c1322c55c1275bc5c11c134cc112eb68c10ff2eac0f7b388c0eda9cac0e62d03c0c99b53c0b3447cc0ad0e6bc07bc497c047c27ec041c7fec02a43eec029304abfff0248bfee87bcbfe2099ebf9f4a40bf9a88d3bf96f89dbf92edb9bf861b63bf82158c
  | 7, 35 => 0xc952a32ec951df9bc94fc850c945605bc92ddc4bc92853b7c90df1b9c909674cc8f9ad78c8c84686c8c44279c8b49109c8ac7daac87f1780c871f6cbc861f688c8425451c83e3575c825cba5c807e7f0c800b15fc7f61b65c7e6de3bc7d6f5bac7cf4429c79902aec7846e85c76058dbc72e71cbc719b769c6f4f36dc6ce09bdc67ed741c66834e2c65ac91bc6582877c639282cc627700cc62571aac61f94d5c61e73d1c5fce653c5f95e5cc5e44d54c5c1ba04c5bbbe75c59b4121c5850d05c57678aac56630fac55a2346c544ca0dc537b917c53386e3c5321e52c53154c8c52bd675c5049210c4dc8a9bc4aab6ccc4a68e92c4a55fa2c4a27a40c47e3942
  | 7, 36 => 0xcf766348cf5fe9edcf4c4c6acf407144cf1008b0cf0cfdf0cf007eb0cefda36dcefcf6b9cec931e8cebd4ff2cead288fce860bb7ce85770ace7c4248ce638dd7ce428ef9ce3f13f1ce229952ce21b05ace143b7dcdfef3fbcded8847cde4a846cddc2cc9cd88a925cd886acdcd7b9949cd679067cd3d5fe9cd2dcdf1cd203388ccf20270ccc662e4ccb0237dcca371dacc9c318dcc88d239cc76e58bcc6d2b70cc669e25cc493475cc478247cc3dd6abcc3033d8cc15e770cc057ca9cbedf5bbcba16045cb91f61acb82671bcb53f772cb214f4fcb159846cb05e4b0ca9d12e7ca8794b4ca5cb037ca3efc4eca0578e5c9ca2314c9c41893c994b0ecc9815435
  | 7, 37 => 0xd5221d85d4fca1f7d4e71ac7d4c61c2dd4ac1b9bd4a41cafd4a27a0dd46da0e1d46a395dd45cea96d4467142d43ee6d4d42cc3efd417075ad40d082cd405f18bd4035e0ad3f0c7d1d3dcceafd3c3a301d3c0abc0d3beedddd39c51fed39c40ead3984e2ad34d1e49d2c617f7d2bf91f9d275bea4d263a3ccd2239776d2218c4dd202a09cd1f036bad1d9204fd1a91410d1a54692d174ff90d17164efd16d7dc2d168923cd16747ead15ac8aad1516c83d144a0a0d140a754d13bee57d130158dd10a9143d0f9b3c2d0e8f49cd0e5aa67d0b306e6d0af28cfd0aad1dcd0942b99d045cd86d0344fcdd02833bad008f986d008803ecfce2b98cfb91ec9cfb41cb4
  | 7, 38 => 0xd9ec8cf9d9c529f5d9baf25ad9a827dbd9a07129d969bdaed9657497d9541a87d92f797bd91d90e1d90c5cb6d902d596d8d29febd8c49050d8c02ba6d8b8d13ed8b84927d8b3a6c1d83d9c09d8233b4ed7eff94dd7cd678fd7c0e84fd7b888aed7b762f6d7a57b10d79fc674d7992954d755e02bd74b9fccd747250bd739dc77d72631afd723b091d7081d77d6f55ebbd6ecf6dfd6cee20ad6b70195d6901927d6751751d670a0d3d66adc9dd66a4724d6617c80d654ba97d64c5e49d63718a9d633f60ad63167d1d63069a2d625efdbd621e117d61d082dd6076318d600bbaed600ba5dd5fe0f03d5f55755d5cb5d14d5b26c0fd5723b89d568b0f1d53a5323
  | 7, 39 => 0xdf5e8ecfdf565032df358e02df2ab0c3df0e1470deea97d0dedfcd84ded644f6de6f68a2de50faa1de495e59de2863bfde1e15cfde1622acde0c226bde096a95dda7b50cdd87a3d8dd777b33dd6ea5dadd5f9754dd5876b7dd4a099fdd455094dd3d3700dd23eededd1950dedd191330dd188955dcd3cf97dccb7daedcc2863adcc11cffdca5f28adca588b8dc9f5b07dc53bb0bdc48edbadc3a75c6dc31a644dc2f9540dc198727dc185a64dbef145fdbc2816ddbbbd8b2dbb49797dbb380bfdbb068d3dba99926db8828b0db8792ffdb80ec10db57c61adb5596eadb3e4505db2d59dedb2656a1dae8fa02dad63e3ada706628da4d867dda40abe1da208f12
  | 7, 40 => 0xe3f6a68ee3e8e48ce3e115d3e3e10bace3d9d697e3aa4360e3a2571ce3932ba4e37b7936e36cade1e36622a8e353efe6e353a926e33adfc3e329c42fe31ab5a9e316bd54e30f56ece2f08521e2e37376e2e25028e2c2be6be2b088c6e2a5312be2a40986e293de15e2690cf4e243d4c0e2279065e2269ec9e2134819e2079320e1e899f6e1db0a1ce1d46842e1b23c2ee19bcdc4e1843e2ce182e072e17f25fde144e1cae13de105e13cfe9de13c0a65e123dac1e11b01c6e0f8803fe0df838de0cf0ae9e0b62dfee0a04c60e0958d46e07037d5e05786c3e02fe6a6e02eee7ce02ea024e0277a65e01c9ac7dfe41a30dfc005fcdf87101adf7e4a35df6f9a27
  | 7, 41 => 0xeac73b67eab89a10eab87239eab46117ea993233ea86bbddea8212b6ea5ac554ea4dbb54ea2c7e8aea0dd1fae9fc7404e9f0726be9e44460e9d2a346e9615dc4e95de944e9061e23e8d49d57e8bdf12de8b96856e824142ae7ff7344e7e61875e7e545a2e7e1bd1ee7ce666ee7c40904e7bf7392e7aefbcee7ab016fe7962871e772088ce74bdd42e6f6c964e6ebad45e668c321e619fd63e603d098e5fdd998e5eb0704e5d3c32de5d309aae5c06ca2e5abbc3ae59e1bbbe5840e29e580e850e57f5db4e56d3d5be5661d35e53031e4e520dbefe4d7559fe4cb9d88e4ae3a4ae491634be485ba91e482eb0ce47c4251e46b6022e441dd62e43165f4e401dd14
  | 7, 42 => 0xefc8a02fefb97255efa14faeef728f91ef660c43ef5f6388ef2bee39ef189e53ef03871eeefdf988eec995ddeeaa9cb3eeaa50fcee9f484bee9ecfa0ee893859ee5ea42fee5c41c7ee587d50ee232b98ee0f2c2aee0badebedd4fa86edbe51e7edbb4d49edb1d2a7edaa811fed8889f2ed853575ed235c24ed22a832ed0e748aece180a5ecd489f7ecb0f16cec95637bec6d7210ec63bf3bec48cf8fec3abf8bec319ce4ec268c47ec20b726ec1a5c24ec1a55b1ec18f9fbebf8487bebf694d3ebea2dceebdb1f48ebcdba36ebc656c8eba62559eba35667eb936030eb8a2c20eb7388ebeb693e5beb50b2f4eb477ce2eb2716bdeb1ba777eaf3ab7dead661ac
  | 7, 43 => 0xf51b9b1bf4f61812f4eb92e3f4df953bf4d3bca8f4cad83af4c76597f4b52652f4a87c20f4a23e7bf494a606f48dc47df47bcb1df4668ef8f4628877f45db4d0f43424c9f42e624af4216b0bf417d57ff40ddffff3e928d1f3c3f0e4f3b3c8cff3897bc9f3709640f35e7998f3412ecff32ad085f323f456f2db4fabf2c866d9f29d48ebf28e22a6f287ca2ff264f621f26323a3f2536c16f24d3e18f2467e6df2366f09f234ecb7f1ee5b8bf1d41850f19ff405f19517eaf1474d74f13e1ccef0eb88a8f0ca90eaf0c94cbff0b3f493f0b3b958f0af8180f0a226bdf09c7637f08ed00df05a6807f033ef0af008d9a9f00646fbeffe0a6feff5c473efd50b66
  | 7, 44 => 0xfb1d43cffafeb6b5fafe024efaebec65fad838fffad4f1fafacdb0a8faa06856fa96f7fdfa73d564fa6d2ca9fa0eb0fffa009b7ef9deadd5f9dc8960f9ba22c1f9573119f93ef3d4f926833ff906bdb1f905cab7f900f0f7f9009b8bf8f9f519f8d54773f8c94348f8aa079bf85763bff7ea53a7f7cd2e3af7c4f1aef7bb82e7f7aedcd5f7ae3510f7a652a3f785e04af76bee8ef766e720f7610cd8f7481018f7454094f72cb833f709ad7ef6cd4f05f6be407ff6be1b59f6a6a6fdf6819ca5f674c7e6f6728ad6f665e77af64e45d9f60933aef5ef30d3f5e3c5c3f5c9ffdaf5aa601df59c2682f59009adf574474bf55cc17ef55246cef5353541f523895d
  | 7, 45 => 0xffed5e5cffe8da52ffe836c7ffdf9f6affd52eb8ffaaea1cff8e117aff797c13ff76e918ff6babe3ff68985bff49b02fff27f417ff206256ff17005dff0e5f39fefc7330fed01455fecccd56fecbb93dfeb05e48fea8ae78fe6c9d00fe50734cfe2f774dfde4a316fdd7a6affdb3b671fdac0e7dfd9c6aa0fd942647fd75bc15fd5d2f32fd3d5f87fd3b8b21fd1e2335fcc3a50afcb365c7fc86c718fc792c06fc5978d2fc34924efc09642efbfa40a1fbb3eaeffb9fd784fb8547f4fb8189c6fb7b65c8fb763187fb71f144fb44f4a7fb3400eb
  | 8, 0 => 0xa79ceff0a7084620a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109d68ccf09c00ece09bf261d09b19a350959750709362f25092d7b59090539cd08f35af2089092cb085d45d5084ce4640833f081082f42f208132e7707db97c807c4f17b078c2302074f616d072f7f9a06f85203069910f8068a0226066f95b70650719206313f630611f02b05dedabf0542e9eb04f8aa7204d9263804c06354048b09aa04782a160455b2390449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b02b2e7c002aad2c5029f3d0302364b0c0207384501dbcf08012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461000825aa
  | 8, 1 => 0x143b447a13f1825713e03d4013d5d67113b9b2991398ef501383d228137f559c13741cbf13525e14133beb4813172ba71306919e12dcf80212afea6012859ef0127e084312125046120d0f3e1203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f7105fae6e100673930fd78a7a0fccaf800fc3b1df0f5b4b4d0f597a970f4b63b70f3fa5900f3ad1d20f3808bd0f0eb80d0ebf39420ebc67fb0e0815b50dcb36fc0dadfa5a0d82bce40d3268a60ce9471e0cd5cba30c96cc030c773f860c5d09e50c51f0e90c3965cf0c0d30c80bfe0a830b0609310adca4e30abeb7b10ab35a530a944c7d0a7c280e0a7b81a9
  | 8, 2 => 0x211ed87820e76f1520e0c95520d53b2f20d44a15209f6777207f55312073dbac1fdf7d941f7a0c981f6c42e51f598dcd1f233dd11f1de2f31ec5cdd51e6c691a1e1f0c7f1dedaf2f1de9b2d51d6cc1251d29cf891cf51ab41cca14431cb620801c4f9d401c4397801c429a3b1bfa5e071b7a5e6c1b5837d81b2c93f61b23c1681afe2ed51acd78dd1ac0a6871ab270b81a8a871e1a69146e1a3c9bce1a19358c1a0a904719d9378519cec22119adf713198c7073194af0fa191da05119056fde18f6971718d249fc18a1d5221884162217d0b1b817beeb92179e92531795e897168f19c1165c071915ecdf7b15c9f8f41526407d14e4c63814a557e014675938
  | 8, 3 => 0x2c54b4db2c1b908a2c07c3d52b7606152b745f432b6edaf12b6276682b61d0852b1fd4852adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e2299e18fb2946da27292cd5a028f77bf628e43b1e28d33cda28c93b4a28775138283e128927b71d742770017727335ae826e82b012651bd6226404a90263c19f42629e4ba2617efd52603f20d25eb3ab625c7729b25b09a14258b0893254a64ef25050bbd24bbdf59247c3e7f24582c84242898c82417f12f2406283b23d66c0123d4433c23c8f7f123ba19b0237cdf7523511c7e2337f35b22cbe4a522a83ace227957f72276c645224ab5592192b39b213adaef
  | 8, 4 => 0x36b8da2f36703f893670394336652eb036650291362d840b360eea82360b263135d682b235a63ddb357b37053539ee0d351f28e73517af4535099d5034fd8f9434f2412834ee810e346df122343d60ba3415ef49340a2dc333fa8a6f33c660013380ffa7330fd5ca32f7a62632ebe77732d3b4783281b02f326090e23242a89b322fe9df321af5983211bcff31e4c1ee31caa44b31a90883316461b03157935130f8a76830ef0df930be63352fd2b83c2f407caf2efb36e42efa42272ee480802ecb0af82eaf12402e8161812e5ad0f42e4d59812de250752dc2dfc42d9c2f0a2d964cd22d8fa4172d85324f2d616a342d0125432c76797b2c75d4d22c6d94d3
  | 8, 5 => 0x4127055140fbaa5140cb005240bb737440656172404f1c0b404bf1994005044c3ff68f7c3fb6052e3f96d4a93f6bf1183f3c68383f236fb03f22939f3f2081f13ef727893eeef4383ea9d6383e95daab3e8e344a3e70b6583e26646d3e050c1e3dd5d1c13db6d5af3d79f0be3d64d1663d5b38783d4653de3d421e443d156d413cecc7523ceb48163cd658e83c9cdd8f3c82caf53c5a87423c1a0eb13bef7fd43b7a38d33b6409d33b6203c23ac240543ab903833a93fdb63a909cad3a5d6d8d39b5888339a40a0839a231d33969f3d63958a0f3394fb8b4394f0793392c4c5d38e1339038b59803379bce51378e462f37839df337599ab23758d8c136c21e23
  | 8, 6 => 0x4d1f0d0a4d0926484c976bcf4c197ce34beff0934bb054c54b8bd0864b7de2204b68370a4a3e12424982a83a493fdda9490f85aa48c49ed048812873487a726248729a87485d335648262bfc47b97a1f47aa8650479eb2bf4763d512475dbbe84747e7a84745eed14732c7a147311ff74729fcca4719203d46a7880d467d24f34674aa7a46710d20466ebc01465f8381462e36a1460f732745c4a49d455d472e4553225e455186bb454ab35b451c491b44fac76444a1f912446905d64464ac9d43ce3f7143a7e3b54328eb01431145a443007ac442a966054273a13c426ce242423154884210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b
  | 8, 7 => 0x5b0a368f5b03cc9f5abc8ed05ab1743c5aa50f235a9e160e5a659f515a3189ca5a07587a59e10fc7598a107858d9d41758afec955843cc14583fe4dd582b812f57fe302e57b36da457897d185709eed657071c3856f6dacc56cab36256bc14ea55ca6f1f55802c59555817c955432b3055229a3554faa4b6548865cf547a381d53f2a6e153af9a6d53a138d5536d36bc52f4ce4052d9dbb352c743405288adbf52877815526dcb4f5263dbb45259d3f65214412e520cb61851e8ca4851b693ab5169f3c25146eedb50cbe845504068654fd860234fd5168d4fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984ddd2f934d8b8bdc4d654bd94d625a1e
  | 8, 8 => 0x64ea79b1648b31c7641f1403640b0b2163edca6b63e0daa3637cf86f6379968f632cf89862e4a82462e1516562df2e226256236e623d59bb61ea5a3f61cbcfb861c4ca0961aab76f619d587e61705634615fcb716151ec7461437d3a612176f4611f4c95610435b360de9ed75ffebdc45fe8db155fd157055faa0f485f42f66a5f0070025ee1b02f5ed814615ecd2f0b5ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d2251fb5d220a4f5d17cb925d16d8ca5cf92bd15cd9d4965ccd19515c99a7b05c84385a5c5f392f5c5a729c5c4f4d0e5c2887bf5c19f3645c09abb45c0969285bd7019d5b642e405b4e31865b104e75
  | 8, 9 => 0x6e6463096e6019a66def1a866ddf9bf86ddf391b6dc9ac696db8b9526db13d6a6d9071996d9049156d7021b16ce1db266ccba2d86caaddd26c7230226c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6be756ea6be59fe46bdfc9916bc50eb06ba28d866b6945db6ad2bbe86aad1ab56aa615616a865dcd69dfb63469b0504269a020e96992b6f76990f250698745fb696c7d4d6905f1de68cac957686b79bd6865a0126820446d6810f87c67fe436467fd978d67d1ec9567c38335679d2e7c6718f764670c27f966a00faf66963696668492776633c4bb661c891c65a9e55465a3f96a65a07173659bd6d4658d4dec6589e6d0657e3cb1653f8376650d0185
  | 8, 10 => 0x78bbf1df789c2ad678684b4e781bbe88781b5a2d7761408c775fe21d7703944876f5200b76ce8273769239d8767fbeac7656ba3b763302ef7610422375f5044775ae762f75a33844757c98e9757993917546e97a7506df3b75001a6b74c2d76b74b531aa749a9120744b2fc67433b9e77432ac4a74202eff740d023d73f5bfea73f2d57473ed845973e2a59b73d8428573d6544573c806ee739aba4d737eae2a736600f472f0848b72de8bd97265fc27724be98d723112c271ed8a39716e180b712eded37124643070c409cc709f29e0709007b36ffb47d66ff842d26fe72bac6fe334a96fc605806f7703606f18262b6efb5b9c6ecbe70b6e9f6f316e99fac6
  | 8, 11 => 0x82912c53826e74648269d1828245fc6c81c436db81a96b4a81825f168162dfe380f8674380bf2f2980761e00805cdfa18059a252800163fe7fe33ba27fdacc907fd0a08c7f4e6f717f3218677f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7dc3de7e7dbe67387d8efbe07d7af2fe7cd1c3137caee35a7c64df8a7c5b23ec7c5139427bf5a68f7be7163e7be224367be06ce07bc5fc4b7ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b2665c67b0689127b0410d47ae5581c7a915ed17a7d51517a73dcc57a72d5957a4dbe1a7a4a86af7a32246e79eed83c79eac4a479e4cdcf796de2c77947844079413ee2790c87ae
  | 8, 12 => 0x8e70a8f48e53f6198e51afca8dc667328dbb17a38d9263128d8d8c8c8d7d2b808d7050208d6196138d0962348cf9d90f8cf5db518ca08ee28c39ef2c8bfe1f158bf9ac1f8bd8affb8bd5dd3d8b44b64e8b313f378af104c38aebb8cd8abc432d8a80765f8a59084f8a31c075897f98c8891d8b73890870db887fc317887d9a7e8836d17687eccaff87d44ae6878f7c00878bfb77873e4523873abcfc873a781286df1b5f86a9c1b5869920c38679d8ee863e8dca860986fd85e9baae85d3cf8785618e7785096e7584c7ef0684a4eb09848e733984833e2e84554d618429fe2383f51b858379858d8335bccb8319792382fcaaae82d244e082bdd06b82af41db
  | 8, 13 => 0x9a6fb1559a2e810c9a24df759a1ae87b99f3538199e605dd99a889eb9980045f99563c299953801d98a02c33988a940b9856c76d980b9786978a38e5973ed5bb971d1063971b78fa971b0b0c971576b396bfd52d9676bde995f6170295beaa3695b644f095a5e4029575775e956f33f79535e3b29501a08594c2039894ba15be94964da39462b9ff9422854893ef512a93ed392e93b4f316936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492271bc392251e7692239134916cbbed913ca0a89117501e90f3b9b090e1f93d90ca03d590bdf75290bb5efa904481bd9016997d8fd5b8278f7e85b78f532f108f50254b8f0d1f5a8f07ff298ed83cbc8ebfc4d9
  | 8, 14 => 0xa69ea38aa676e48fa641cd3da624e046a6233895a6132c8fa5b90342a5979a20a570bcdca54897d8a53e5d47a5131d6fa503ab16a4c972f6a4219285a3bc95ada390573ea381d7eaa2dc573ea2bcd0bba2856c09a2801d8da250b03aa23a47c4a22ad984a1f93924a1dd5d1fa1227608a11191f4a0cdf1f5a0996627a0580e3aa02f27bea01ea3699fdffdca9f9d36f59f796eda9f7083209f665d639f1e214a9ea809f79e7fde839e6b37349e57715f9e3da5289e37d6e39e2ebeaa9ddc40279d9b0b2d9d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79d1ccf2c9cc887c49c702a6a9c2db8489bdba5659b2729919af4a6149ac5a49b9a74c3bf
  | 8, 15 => 0xb2eae545b29d1a79b288bb04b2840b19b270e6dfb1c7f7b8b1b9b89cb1aaa775b1835a13b12b8a76b1209a82b0ba412eb07988ffb074c118afe6373aafb0dd90afb0ccd5af18598aaedf1bd4aed3962eae42d19aae13f666adeac070ade478c5adb40031ad3efc7bacd12ef0ac905a35ac857047ac36fad4ac0707d9ac040c56ac03c689abd6dc81abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab658904ab623f55ab5143c1aaab0016aa913bfaaa8f5ebaaa83b7faaa179779aa0ea173a9dcb0daa9873909a9167427a8a06769a87d0737a86d7689a854886da850758ba8249728a7d6ccb2a7b6a8d1a7b45779a787170ba7451c10a7325707a6c36e48
  | 8, 16 => 0xbe91cc00be9151c1be46a967be3cff8dbe33af47be137c31bdadf2e6bda79e73bd803bb0bd343ab3bd29a123bceb6dddbcd86f7ebcb2b5c1bca839f7bca76cc7bc61b383bc493651bc2f8825bbec2fc5bbe65413bb73ec4ebb57e24fbb4b2d4bbb314856bb004d94baf6b536bad4500ebac7e909ba84f501ba7e2584ba6412eaba5dd02cba193071b9b6b765b94a71c2b917cd8fb91526ddb8d96746b8a6039ab893fc46b87c35b6b873dd03b7f3667ab777c4cfb74b13ccb7304f88b6e81122b6c6f64cb6b9fdb8b6b87180b6ad522db64c94f2b5f3d32ab5c96880b54ee1f2b5416367b3a73663b398956eb38388a0b36f1e86b359fd8cb3491b5db3294770
  | 8, 17 => 0xca61dc07ca5fb61aca247a61c9eba3e0c9c5b1c5c9723d2ac95ae30ec93813c2c8f9ad78c8df9adec88e04d1c8200e9bc8056c20c7b2b977c78ef939c74fc98cc749d4ecc712a95cc665ab70c65c11b6c5d12534c5abd77cc5abd254c57e8c6bc57678aac56e85b2c541960cc4fea445c4c3a943c439c78cc401c7bcc3fbbc62c3c94e1ec397ce49c35c2706c33e8f23c31a71ffc30c1d85c2f82f95c2938dd3c28895cfc2797b39c25b793ec24ca125c24a4dcbc23db30dc2054b3fc1c961a3c1c7c6d9c1a17268c1905420c1666d39c11ea7c2c1162fb5c0b1d38bc0847af0c05ae385c01f313fbffa6377bf932072bf92edb9bf45b7d7bf344d4bbf043721
  | 8, 18 => 0xd4a765cad4950c5cd46d5c29d4555e61d4289873d4029aa7d3dcceafd3c2bc15d3803890d3770f2dd3360f72d3261dd9d303e22ad2ffd68cd2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed2239776d220727dd2093797d18f0176d170931fd134612bd12c9509d0cad57cd0c5d5bfd0a58c92d0a04b2cd08ef8b3cfe6e6c3cfa4eee7cf7e006acf2bfc21cf1e1ca8cee4c0d7ce88a557ce21b05acdfdc547cdaa8891cd8669b3cd75390ecd3d5fe9cd087d4bccf611f9ccc2315bccaea0ebcca371dacc498e70cbf8a2e1cbc2a3a1cba16045cb9ed109cb56f0a8cb53f772cb4cccc0cb0bf4d2caff024acaea6e3dcacc134fcaada87dcaa8a944ca6f605d
  | 8, 19 => 0xdf7e4a35df752a01df632782df3590d5df333469df3041e7deea97d0ded08536dec9a6b6de2863bfde2301cdddcd7784dd836026dd82e64bdd4e61d9dd2676c2dcdb46dbdcae7700dc73032bdc400327dbfc84aadba8f6f6db9cc1d4db8792ffdb6181a4db22e5a3db1f1e4fdb194a79db1011a3da67937eda3e4308da3bba91d980a4dad965f631d92f797bd909a4cbd902d596d8bf007fd8a058a1d85ec19bd8233b4ed7a55292d76b586dd7575791d744e4e4d7202886d70629ebd702bf77d6d9413cd6901927d64c5e49d63718a9d621e117d6069045d5a17579d57b2f68d5785759d56e1b5dd54d50f2d544fd3ed513ef94d513864bd4f48d21d4e71ac7
  | 8, 20 => 0xeb6e52dfeb693e5bea8212b6ea5ac554e9ece1f0e9c11186e9b0e5b2e98d012ee98519f3e955a311e90c618ae8b74285e8a34a82e815afe5e7b46f4be7ab016fe7a23e5ee79942e3e7919837e7489cb8e7484ecae6c9add1e6b6c017e682d354e646e807e642a797e60659a2e5e6e061e5d309aae5b9d19ce5b3348ae59bb07ae56d3d5be548998ee5439b84e4fa4eb6e4f1973be4ee52bee4c3df4fe48b24f7e4491768e3e7eb29e3db6be9e39c45fae3693597e2b31bb3e2699555e25122e0e2079320e1daa23be1b418c1e17f6a1ee145aa89e144e1cae11b01c6e052c65fe02ff8c6e02eee7cdffc3c88dff6d8e6dfdc66f4dfdbee33df995cf2df80c0bc
  | 8, 21 => 0xf5fca222f5d284e5f5c820e0f589f083f50052a3f4eb2b32f4ea3e47f4e5aef1f4c26ffbf4a87c20f43ab31cf42ebc7ef412b20ef3f7ad9df3e99500f3af6996f39a63bcf3481209f2d80fa1f2d2750bf2becd6af29d48ebf28e22a6f2721ab8f2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf11ca230f0fd7c3cf0cb414af0ca0198f0c94cbff09d6ea6f09436cef07ed1b1f02010b5effe5403efced22eefa70086ef8f5aa1ef602a22ef56e089ef463ff4eec995ddee9ef714ee7ae469ee5c5056ee43f5cfedd61869edc89cd9edaebc5ded87fde6ed529dd5ed4cb68ced407379ed235708ec628b55ec49cb77ec02065ceb9a0147eb937f53
  | 8, 22 => 0xffdd1f43ffa59132ff6babe3ff4ee851ff42f187ff27f417ff1600c5ff11ddb5fea82cddfe4a5a22fe1aa226fe120a71fe02d276fdcbb131fdae81a5fd7c02acfd22c8dffcfd74c7fc959272fc566e63fc481500fc1715cdfbd7cab9fbb7c077fbb07c3ffba678c4fb8c9ad2fb7f6cb6fb443382faea3f8cfad91c3efa8ae9a3fa551912fa3b72c5fa15893bf9cf5244f98822def9305a69f891dd94f886cad6f83aaf27f8213c27f7e6f7f4f7e43a7df7cd2e3af7c4f1aef7984b9cf7705476f6ba45b7f6b1a46cf65a6128f65271f2f60d202bf6028035
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd8e70a8f485e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f71acd78dd19d9378515d593211467593813753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaaaaffff00000000000000000000cc00cc00cc00cc000000000000000000ffff0000ffff0000ffff0000ffff0000ffffeeaacc00cc000000000000000000ffffaaaa00000000ffffaaaa00000000ff000000ff000000ff000000ff000000f000f000f000f000f000f000f000f000ffffeeeecccccccc0000000000000000
  | 0, 1 => 0xffffaaaa00000000ffff000000000000ff00f000ff00f000f000f000f000f000ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000ff00ee00cc00cc00ff00aa0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffaaaa000000000000000000000000ffffffff00000000ffffffff00000000
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00ff00ff00cccccccccccccccc0000000000000000ff00aa0000000000ff00aa0000000000ffffcc00cc00cc00ffff000000000000aaaaaaaa00000000aaaaaaaa00000000ff000000cc000000ff000000cc000000f000e000c000c000f000e000c000c000
  | 0, 3 => 0x5555ffffffff00005555ffffffffcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00ff00ff00ff00ff00ffffeeeeccccccccffffaaaa0000000000ffffff00ffffff00ffffff00ffffffcccccc88cc00cc00cccccc88cc00cc00ffffeeaacc00cc00ffffeeaacc00cc000fff0fff0fff0fff0fff0fff0fff0fff
  | 0, 4 => 0xff00cc00cc00cc00ff00cc00cc00cc00f0f0e0e0c0c0c0c0f0f0e0e0c0c0c0c0cccccc00cccccc00cccccc00cccccc00ff00f000ff00f000ff000000ff000000f0f0f0f0f0f0f0f0f000f000f000f000cccccccccc00cc00cccccccccc00cc00ffff0000ffff0000ff000000ff000000ff00ee00cc00cc00ff00ee00cc00cc00
  | 0, 5 => 0xffffaaaa00000000ff00aa00000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffeeeeccccccccffffeeeeccccccccff00cc00ff00cc00ff00cc00ff00cc00cccc0000cccc0000cccc0000cccc0000ffff000000000000ffff0000000000000000000000000000fffffffffffffffff0f0f0a0f000f000f0f0f0a0f000f000
  | 0, 6 => 0xffffaaaaffff0000ffffaaaaffff0000ff00ff00ff00ff00ff000000ff000000ff00ee00cc00cc00ff00cc00cc00cc00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffaaaaffffaaaa00000000000000000000ffff0000ffff0000ffff0000ffffccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 0, 7 => 0xff11ff33ff33ff00ff11ff33ff33ffffffffaaff00ff000000000000000000ffffaaaaffffaaaaffff0000ffff0000ffffaaaa00000000ffaaaaaa00000000f0f0f000f0f0f000f0f0f000f0f0f000fafaaaaafafaaaaaf0f00000f0f00000fffff0f0fffff0f00000000000000000ffff0000cccc0000ffff0000cccc0000
  | 0, 8 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f00000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff00000000000000000000ffff0000ff000000ffff0000ff000000ff00f000ff00f000ff00f000ff00f000ff00ff00ff00ff000000000000000000ffaaaaaaff000000ffaaaaaaff000000
  | 0, 9 => 0xff00ff00ff00ff00ff00ff0000000000ffffffff00000000000000000000000033333333333333333333333333333333fcfc0000fcfc0000fcfc0000fcfc0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ff00ff00ff00ff00ff00aa0000000000ffffaaaaffff0000ffff0000ffff000033ff33ff33ff33ff33ff33ff33ff33ff
  | 0, 10 => 0xff00ff00ff00ff00ff00ff00ff00fffff00000fff00000fff00000fff000000000111133333333fffffffffffffffff000f000f000f000f000f00000000000cc00cc00cc00cc00cc00cc0000000000fc00fc00fc00fc00fc00fc00fc00fc00ffffffffff00ff000000000000000000ffcc0000ffcc0000ffcc0000ffcc0000
  | 0, 11 => 0xff00ee00ff00ee00ff00ee00ff00ee00ffff0000ffff0000ffff000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cc000000ffff0000cc000000ff00cc00cc00cc00ff00000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fc00ec00cc00cc00fc00ec00cc00cc00
  | 0, 12 => 0xaaaa0000aaaa0000aaaa0000aaaacccccccccccccccccccccccc00000000ffffffff00000000ff00ff000000000055555555555555555555555555555555cc33cc33cc33cc33cc33cc33cc33cc33cc88cc88cc00cc00cc88cc88cc00cc00ffffffffcc00cc000000000000000000f000c000c000c000f000c000c000c000
  | 0, 13 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8ccccccccccccccccc0c0c0c0c0c0c0c0ffff00ffffff00ffffff00ffffff00ff33333333cccccccc33333333cccccccc55555555ffffffff55555555ffffffffcc00cccccc00cccccc00cccccc00ccccf000f0f0f000f0f0f000f0f0f000f0f000000000ffffffff00000000ffffffff
  | 0, 14 => 0xcc00cc00cc00cc00fc00fc00fc00fc00aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f00000000000000000aaaaaaaa000000000000000000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 15 => 0x4444cccccccc00004444ccccccccf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e00000ffff0000ffff00ffffff00ffffff0ff00ff00ff00ff00ff00ff00ff00ff0ff00ff0000000000ff00ff000000000033003300330033003300330033003300f0f0f0f0f0f0f0f0f0f0f0f000000000fffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 0 => 0xffffaaaaffffaaaaff00aa00ff00aa00ffff5555ffff5555ffff5555ffff5555cccccccccccccccc8888888888888888ff00ff0000ff00ffff00ff0000ff00fff000f000ff00f000f000f000ff00f000aaaaaaaa88008800aaaaaaaa88008800fc00f000fc00f000f000f000f000f000ffffffffcccccccc0000000000000000
  | 1, 1 => 0xf000c000f000c000f000c000f000c000fffffafaf0f0f0f0fffffafaf0f0f0f0f0f0a0a000000000f0f0a0a000000000ee00ee00cc00cc00ee00ee00cc00cc0000000000ffffffffffffffffffffffffeeeeeeeecccccccceeeeeeeeccccccccf0f0f0f0f0f0f0f0f0000000f0000000ff00ff00cc00cc00ff00ff00cc00cc00
  | 1, 2 => 0xccc0ccc0ccc0ccc0cc00cc00cc00cc00f080f080f080f080f080f080f080f080f0f0f0f0c0c0c0c0f0f0f0f0000000000f000f000f000f000f000f000f000f00ffffffff00000000ff00000000000000ffffaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa000000000000000033ff33ff33ff33ff00ff00ff00ff00ff
  | 1, 3 => 0xffffffaaff00ff00ffffffaaff00ff00c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaa00000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0cccccc88cccccc88cccccc88cccccc88cccccc00cc00cc00cccccc00cc00cc00ffffaaaa00000000ffffffff0000000000000000ffffffff00ff00ffffffffff
  | 1, 4 => 0xffff0000ffff0000f0f00000f0f00000ffffffffffff0000ffffffffffff00003333cccc3333cccc3333cccc3333ccccf0c0f0c0f0c0f0c0f000f000f000f000ffff0000ff000000ffff000000000000cc80cc80cc80cc80cc80cc80cc80cc80aaaaaaaaaaaaaaaaaaaa0000aaaa0000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5
  | 1, 5 => 0xffff0000ff000000ff000000ff000000000055550000ffff000055550000ffff00005555000055550000555500005555f0c0f0c0f000f000f0c0f0c0f000f000ffffffffaaaaaaaaffffffffaaaaaaaaeeaaeeaacc00cc00eeaaeeaacc00cc00ffffffffffffffffffffffff00000000aa55aa55aa55aa55aa55aa55aa55aa55
  | 1, 6 => 0xaaaaaaaaaa00aa000000000000000000fffffffffffffffff0f0f0f0f0f0f0f0ffffccccccccccccffffccccccccccccaaaaaaaaaaaaaaaaa000a000a000a000ffff0000ffff00000000ffff0000fffffffffffff000f000fffffffff000f000f000f00000000000f000f00000000000ffffffffffffffffffff0000ffff0000
  | 1, 7 => 0xffffffffff00ff00ffffffff00000000fff0fff0fff0fff0fff0fff0fff0fff0aaaaaaaaaaaaaaaaffffffffffffffffccccc0c0ccccc0c0c0c0c0c0c0c0c0c0ffffcc00ffffcc00ffffcc00ffffcc00cc000000cc000000cc000000cc000000ff00aa00ff00aa00ff00aa00ff00aa000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
  | 1, 8 => 0xaaaaaaaaaaaaaaaa8800880088008800ffffaaaaffffaaaaaaaaaaaaaaaaaaaaf0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c00000ffffffffffff0000ffffffffffffcc00cc00cc00cc008800880088008800aaaaaaaaa000a000aaaaaaaaa000a000fffffffffff0fff00000000000000000
  | 1, 9 => 0xccc0ccc0ccc0ccc00000000000000000cc00cc00cc00cc00ff00ff00cc00cc00ffffffff00000000ffff000000000000c000c000c000c000f000f000f000f000cccccccccccccccccc00cc00cc00cc00f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000ffffaaaaffaaaaaaffffaaaaffaaaaaa
  | 1, 10 => 0xffffaaaa00000000ffff888800000000fffffafaf0f0f0f0f0f0f0f0f0f0f0f03f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffffeeeeccccccccccccccccccccccccffffaaaaffffaaaaffaaaaaaffaaaaaaccccccccccc0ccc0ccccccccccc0ccc000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 1, 11 => 0xf00ff00ff00ff00ff00ff00ff00ff00fffff0000ffff0000ff00000000000000cc00c000cc00c000cc00c000cc00c000cc00cc00cc00cc00ffffffffffffffffccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0ffffaaaa00000000f0f0a0a000000000ffffaaaaffff0000aaaaaaaa00000000f0fff0fff0fff0fff0fff0fff0fff0ff
  | 1, 12 => 0xffffaaaaffffaaaaf0f0a0a0f0f0a0a0aaaaaaaa55555555aaaaaaaa55555555ffffffffffffffffffffaaaa00000000ffffcccc00000000ffffcccc00000000ffffffffffffffffff000000ff0000005555555500000000555555550000000000000000ffffffffffffffff00000000ffff0000ffff0000aaaa0000aaaa0000
  | 1, 13 => 0xfffffafafffffafa0000000000000000ffffaaaa00000000ffffaa0000000000ffffffffff00ff00ffffffffff00ff00fc00cc00fc00cc00fc00cc00fc00cc00cc00cc00cc00cc00cc000000cc000000f0f0f0f0f0f0f0f0f000f000000000000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0000ff000000ff000000ff000000ff00
  | 1, 14 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffeeeeccccccccffffccccccccccccfc00cc00cc00cc00fc00cc00cc00cc00cc00cc00cc00cc00ccccccccccccccccffffcc00cc00cc00ffffcc00cc00cc00ff00ff00cc00cc00ff00ff0000000000ffffffaaff00ff00ff00ff00ff00ff00ffffffffffffffffaaaaaaaaaaaaaaaa
  | 1, 15 => 0xfffff000fffff000f000f000f000f000cc00cc00cc00cc00c000c000c000c000ffffffff00000000f000f00000000000fcfcececccccccccfcfcececcccccccc0000ffffffff00000000ffffffff0000f000f000f000f000f0000000f0000000eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaccffccffccffccffccffccffccffccff
  | 2, 0 => 0xffffffffff000000ffffffffff000000cccc3333cccc3333cccc3333cccc3333f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0cccccccccc00cc000000000000000000f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0fc00fc00fc00fc00f000f000f000f000c0c0c0c0c0c0c0c00000000000000000ffffffffffff0000ffff0000ffff0000
  | 2, 1 => 0xcccccccccc00cc00cccccccc00000000cccccccccccccccccccc0000cccc0000fffff0f0fffff0f0ffff0000ffff0000ccccccccccccccccffffffffffffffff0000555500005555ffffffffffffffffcccccccccccccccccccc8888cccc8888aaaaaaaa00000000aa00aa0000000000ff00ff00ff00ff00f000f00000000000
  | 2, 2 => 0xfffffffffffffffff000f000f000f000f000f000f000f0000000000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0cccccccc00000000cccccccc0000000033ff33ff33ff33ffffffffffffffffffcc00cc00cc00cc00ff00cc00ff00cc0055555555555555550000000000000000f0f0f0f0f000f000f0f0f0f0f000f000
  | 2, 3 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa005555555555555555ffffffffffffffffffffffffffffffffff00ff00ff00ff0000005555ffffffff0000fffffffffffff0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffffaaffffffaa0000000000000000aaaaaaaaaaaaaaaa5555555555555555
  | 2, 4 => 0xf000f000f0f0f0f0f000f000f0f0f0f0f0a0f0a0f0a0f0a0f000f000f000f000faaafaaafaaafaaafaaafaaafaaafaaaa000a000a000a000a000a000a000a000333f333f333f333f333f333f333f333ffaaaaaaafaaaaaaafaaaaaaafaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffff3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
  | 2, 5 => 0xcccc8888cccc8888cccc8888cccc8888ffffeeeeffffeeee000000000000000000ff00ff00ff00ff00ff00ffffffffffffffcccccccccccc0000000000000000ffffaaaa00000000fafaaaaa00000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000fafaaaaafafaaaaafafaaaaafafaaaaaffffffff00000000ffccffcc00000000
  | 2, 6 => 0xffcceeccccccccccffcceeccccccccccfffff000fffff0000000000000000000fc00fc00cc00cc00fc00fc00cc00cc00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cccccccccccccccccccc8888000000000000000000ff00fffffffffffffffffff0f0f000f0f0f000f000f000f000f000ccc0ccc0cc00cc00ccc0ccc0cc00cc00
  | 2, 7 => 0xcc00c000cc00c000c000c000c000c000ffffffffffffffffff00ff00000000003333333333333333ffffffffffffffffffffccccffffccccffffccccffffccccc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3aaaaaaaaaaaaaaaa8888888888888888ffaaaaaaffaaaaaaffaaaaaaffaaaaaa000055550000ffff0000ffff0000ffff
  | 2, 8 => 0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaffffffffffffffffcccccccccccccccccc88cc88cc88cc88cc88cc88cc88cc880f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0ffff0000ffff0000f0000000f0000000cccccccccccccccc333333333333333300ff00ffffffffff00ff00ffffffffffff00ff00ff00ff00ff00000000000000
  | 2, 9 => 0xffffaaaaffffaaaacccc8888cccc8888ff00fa00ff00fa00ff00fa00ff00fa003333333333333333cccccccccccccccc99999999999999999999999999999999ccc0cc00ccc0cc00ccc0cc00ccc0cc000000000000000000ff00ff00ff00ff00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ff00ff00ff00ff0000ff00ff00ff00ff
  | 2, 10 => 0xffff0000ffff0000ffff0000ffff00aaaaaaaa88888888aaaaaaaa888888880f0f0f0f0f0f0f0f0fff0fff0fff0fff33ff33ff33ff33ff0000000000000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa88008800880088008800880088008800cccccccc33333333cccccccc333333330000ffff00ffffff0000ffff00ffffff
  | 2, 11 => 0xffffbbbb33333333ffffbbbb33333333f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f03ff03ff03ff03ff03ff03ff03ff03ffaaaa0000aaaa0000aaaa0000aaaa000033cc33cc33cc33cc33cc33cc33cc33ccffffffffffff00000000000000000000f000f000c000c000f000f000c000c000ffffffffffffffffcc00cc00cc00cc00
  | 2, 12 => 0xffffffffcc00cc00ffffffffcc00cc00ffffffff0000000000000000ffffffff00001111333333330000111133333333eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffaa0000ffaa0000ffaa0000ffaa0000ffffccccccccccccffff000000000000ffffaaaaff00aa00ffffaaaaff00aa00ff00ff00ff00ff00ff00aa00ff00aa00
  | 2, 13 => 0xff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffeeee0000eeee0000eeee0000eeee00000f0ff0f00f0ff0f00f0ff0f00f0ff0f000ff0fff00ff0fff0fff0fff0fff0fff3333333333ff33ff3333333333ff33ffccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c033333333333333330000000000000000
  | 2, 14 => 0xffaaaaaaffaaaaaaff000000ff00000000ff33ff33ff33ff00ff33ff33ff33ffffff0000cccc0000ffff000000000000ffff0000fff00000ffff0000fff00000fffff000fffff000fffff000fffff000f0000000f0000000f0000000f0000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffaaaa00000000ffffa0a000000000
  | 2, 15 => 0xfc00f000fc00f000fc00f000fc00f000ffffff00ffffff00ffffff00ffffff000000ffff0000ffffffff0000ffff0000cccc888800000000cccc888800000000f0f0f0f0f000f000f000f000f000f00000ff00ff00ff00fffffffffffffffffff0c0f000f0c0f000f0c0f000f0c0f000ffffff00ffffff000000000000000000
  | 3, 0 => 0xffff0000ffff0000ffcc0000ffcc0000eeeeaaaacccc0000eeeeaaaacccc0000aaaa5555aaaa5555aaaa5555aaaa5555ffccffccffccffccffccffccffccffccf0f0f0f0f0f0f0f0f0f0a0a000000000cc00cc0000000000cc00cc0000000000c000c000c000c000c000c000c000c000cccccccccc00cc00cc00cc00cc00cc00
  | 3, 1 => 0xffffaaaacccc8888ffffaaaacccc8888cfcfcfcfcccccccccfcfcfcfcccccccccc88cc00cc88cc00cc88cc00cc88cc00ffffeeeeffffeeeeffffeeeeffffeeeecccccccccccccccccccccc00cccccc00ffffffffaaaaaaaa000000000000000000ff000000ff000000ff000000ff0000ffffffffccccccccffffffffcccccccc
  | 3, 2 => 0xf0f00000f0f0f0f0f0f0f0f0f0f0eeeeeeeeccccccccaaaaaaaa00000000ee00ee00ee00ee00ee00ee00ee00ee0033333333333333332222222222222222ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc800000000ffff000000000000ffff0000333333333333333333ff33ff33ff33ffcccccccccccccccccccc000000000000
  | 3, 3 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ffffaaaaffffaaaaffffaaaaffff0000fafafafafafafafafafafafafafafafaaaaaaaaaafafafafaaaaaaaaafafafafffff5555ffff0000ffff5555ffff0000a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000ffff
  | 3, 4 => 0xcccccccccccccccccc000000cc000000ff00ff00ff00ff00cc00cc00cc00cc008888aaaa8888aaaa8888aaaa8888aaaaccccccccccccccccffffffffccccccccffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00aaaaaaaaffaaffaaaaaaaaaaffaaffaaf0f0f0f0f0f0f000f0f0f0f0f0f0f000
  | 3, 5 => 0xffffffffff00ff00ff00ff00ff00ff00cc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cffffffaaffffffaaffffffaaffffffaa0000ffff0000cccc0000ffff0000cccc11115555111155551111555511115555ccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000cccccccccccccccc0000cccc0000cccc
  | 3, 6 => 0xff0fff0fff00ff00ff0fff0fff00ff00fffffafafffffafafffffafafffffafaff00cc00ff00cc00ff000000ff000000aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3feeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0fffffffffffffffffffffffffffffffffcccccccc00000000
  | 3, 7 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0f0f000f000f000f0f0f000f000f000ff00ff00ff000000ff00ff00ff000000333333333333333333333333fffffffff0f0f0f0c000c000f0f0f0f0c000c000ffccffccccccccccffccffcccccccccc
  | 3, 8 => 0xcccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaa0000000000000000bbbbbbbb33333333bbbbbbbb3333333300f000f000f000f000f000f000f000f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 3, 9 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ccffccffccffccffffffffffffffffffa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0ffcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ccccffffccccffffccccffffccccffff
  | 3, 10 => 0x33333333333333333333ffff3333ffffffff0000ffff00ffffff0000ffff00fffffffffff0f0f0f0fffffffff0f0f0f0ffffaaaaffffaaaafafaaaaafafaaaaa00ff0fff00ff0fff00ff0fff00ff0fffbbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f00000000000000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 3, 11 => 0xccfcccfcccfcccfcccfcccfcccfcccfceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa88888888888888880000000000000000ffff0f0fffff0f0f0f0f0f0f0f0f0f0fffffffffccccccccccccccccccccccccffffffffccccccccffffffff00000000cccccccccccccccc8888888800000000f0a0f0a0f000f000f0a0f0a0f000f000
  | 3, 12 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f055555555ffffffff0000000000000000fffffffffffffffff0f00000f0f00000ff00ff00ff00ff00ff00cc00ff00cc00ff00ffffff00ffffff00ffffff00ffffffffffff00000000ffffff0000000000
  | 3, 13 => 0xaaaaaaaaaaaaaaaafafafafafafafafa05050505050505050505050505050505ffff0000aaaa0000ffff0000aaaa0000ffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaffffffff00005555ffffffff00005555
  | 3, 14 => 0xeeeeeeeecccccccc0000000000000000ff33ff33ff33ff33ff00ff00ff00ff00aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffff00000000ffffaaaa00000000ffeeaaaaffeeaaaaffeeaaaaffeeaaaafffff0f000000000fffff0f000000000
  | 3, 15 => 0xaaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff0000033333030333330303333303033333030ccccc0c0ccccc0c0cccc0000cccc0000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e00f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fc0c0c0c0ccccccccc0c0c0c0cccccccc0000ffff0000ff000000ffff0000ff00
  | 4, 0 => 0x55555555505050505555555550505050ccccccccccccccccccc0ccc0ccc0ccc0fe00fe00fe00fe00fe00fe00fe00fe0000cc00cc00cc00cc00cc00cc00cc00ccf0fff0fff0fff0fff0f0f0f0f0f0f0f0aaaaaaaa00000000ffffffff00000000ffffaaaaffffaa00ffffaaaaffffaa000f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 4, 1 => 0xcccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffccccccc0ccccccc0ccccccc0ccccccc033333333333333333030303030303030f000f000ff00ff00f000f000ff00ff00ffff333333333333ffff333333333333ffffaaaaffffffffffffaaaaffffffff11111111111111111111111111111111
  | 4, 2 => 0x5555555555005500555555555500550000000000ffffffff0000ffffffffffff0000000000ff00ff0000000000ff00fff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030aaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccccccccccc0c0c0c0ccccccccccccccccffffccccffffcccc
  | 4, 3 => 0xccccc000ccccc000ccccc000ccccc000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000ccccccccccccccccfcfcfcfcfcfcfcfcf0faf0faf0faf0faf0faf0faf0faf0faaaaaaaaaaaaaaaaa0000aaaa0000aaaafefeaaaafefeaaaafefeaaaafefeaaaa55555555555555555500550055005500
  | 4, 4 => 0xfcfcfcfcccccccccfcfcfcfccccccccc0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cffffaaaaeeeeaaaaffffaaaaeeeeaaaa00ff00f000ff00f000ff00f000ff00f00000555500005555555555555555555503030303030303030303030303030303fcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccccccffffccccffff
  | 4, 5 => 0xffffaaaaffffaaaaffffffffffffffffffccffccffccffccff00ff00ff00ff00ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000fafaaaaaf0f00000fafaaaaaf0f00000ccccccccccccccccc8c8c8c8c8c8c8c8fffffafa00000000fffffafa00000000f0f0c000f0f0c000f0f0c000f0f0c000
  | 4, 6 => 0xaaaaaaaa00000000ffffffffffffffffccccccccccccccccffccffccffccffcc00ff00ff00ff00ff0fff0fff0fff0fffccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff00000000000000000fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0ffffffff0000ffffffffffff0000ffff
  | 4, 7 => 0x5555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa000055555555000000000000000000000000cccccfcfcccccfcfcccccfcfcccccfcfffff0000ffffffffffff0000fffffffff0f0f0f0f000f000f0f0f0f000000000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaa
  | 4, 8 => 0xf0f0f0f00000f0f0f0f0f0f00000f0f0f030f030f030f030f030f030f030f030ccffccffccffccffccccccccccccccccfcfcccccfcfcccccfcfcccccfcfccccc0000ffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccfffafa0000fafa0000fafa0000fafa0000
  | 4, 9 => 0xff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333ff0fff0fff0fff0fff0fff0fff0fff0feaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaacccccccccccccccc0c0c0c0c0c0c0c0caaaaaaaaaaaaaaaaffaaffaaffaaffaaffccffccff00ff00ffccffccff00ff00ffff0000ffff0000fcfc0000fcfc0000
  | 4, 10 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0cccccccccccccccccccccccc88888888f0f0c0c0f0f0c0c0f0f00000f0f0000000555555005555550055555500555555cccccccccccccccccc88cc88cc88cc88ccccccccccccccccc0c00000c0c00000ffff0000ffff0000ffff0000f0f00000ffffeeee00000000ffffeeee00000000
  | 4, 11 => 0xffff0000ffff0000ffff0000cccc0000ff00ff00ff00ff00ffffffffffffffffccffccffccccccccccffccffccccccccffffffffffffffff00ff00ff00ff00ff3333330033333300333333003333330000fc00fc00fc00fc00fc00fc00fc00fcaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00
  | 4, 12 => 0xfff0fff0ff00ff00fff0fff0ff00ff00aaaaaaaa22222222aaaaaaaa22222222ff33ff33ff33ff33ff33ff33ff33ff33ffff0000ffff0000f0f0000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaaffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 4, 13 => 0xffffaaaaffffa0a0ffffaaaaffffa0a0ffffff0000000000ffffff0000000000ffffffffeeeeeeee0000000000000000ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ffccccccffccccccffccccccffccccccffffaaaaffffaaaaeeeeaaaaeeeeaaaa0000cccccccccccc0000cccccccccccc00000000000000003333333333333333
  | 4, 14 => 0xaaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000cccccccccccccc00cccccccccccccc0055555555555555554444444444444444f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffaaaaffffaaaaffff8888ffff8888ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000
  | 4, 15 => 0xccccccccccccccccccffccffccffccffcccccccccccccccc00cc00cc00cc00ccccccccccccccccccc0c0c0c000000000cc00cc00cccccccccc00cc00ccccccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f30f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00000000ff00ff0000000000ff00ff00ffff0000eeee0000ffff0000eeee0000
  | 5, 0 => 0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccaaaaaaaaaaaaaaaa00aa00aa00aa00aaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffffffffc0c0c0c0ffffffffc0c0c0c0ffff0000ffff0000ffff0000ff000000
  | 5, 1 => 0xf0f0f000f0f0f000f0f0f000f0f0f00fffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f00ffffccccffffcccc00000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 5, 2 => 0xffffffaa00000000ffffffaa0000000000000f0f00000f0f00000f0f00000f0f0000aaaa0000aaaa0000000000000000ffffaaaaaaaaaaaaffff000000000000ffffffffffffffffcccc0000cccc0000f0f0f000f0f0f000f0f00000f0f000000000ffff3333ffff0000ffff3333fffffff0fff0fff0fff0ff00ff00ff00ff00
  | 5, 3 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ff00003333333333330000333333333333ffffffffffffffff0000000000ff00ffffffffff00000000cccccccc00000000333333333333333333330000333300000000aaaa000000000000aaaa00000000555555555555000055555555555500000f0f0fff0f0f0fff0f0f0fff0f0f0fff
  | 5, 4 => 0xff00ff00ff00ff00f0000000f000000033333333333333337777777777777777ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffff0000fffff0f0ffff0000fffff0f0ffffffff33333333ffffffff333333333333333300000000333333330000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00
  | 5, 5 => 0xff00000000000000ff00000000000000f0f0f0f0f0f0f0f0f0f0f0f0f000f000ccffccffccffccff0000000000000000f0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffaaaaffffaaaaffffaaaaaaaaaaaaf0f0000000000000f0f0000000000000ffff0000ffff3333ffff0000ffff3333ccffccffccffccff00ff00ff00ff00ff
  | 5, 6 => 0xff00ff00cc00cc00ff00ff00cc00ccaaaaaaaa00aa00aaaaaaaaaa00aa00aaffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaacc88cc88cc88cc88888888888888888811111111333333331111111133333333cccccccccccccccccccccccccc00cc00
  | 5, 7 => 0xf0f0f0fff0f0f0fff0f0f0fff0f0f0ff0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c00000000ffffffff0f0f0f0fffffffff33223322332233223322332233223322f0fff0f0f0fff0f0f0fff0f0f0fff0f0eeeeaaaaeeeeaaaa0000000000000000afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 5, 8 => 0xeeeeeeee00000000eeeeeeee00000000fffaaaaafffaaaaafffaaaaafffaaaaaffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00fcfcccccccccccccfcfcccccccccccccf0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa
  | 5, 9 => 0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f003333ffff3333ffff3333ffff3333fffff0f0f0f0fffff0f0f0f0f0f0fffff0f000000000ffffaaaa00000000ffffaaaaccffccccccffccccccffccccccffccccffff5555ffff5555ffff0000ffff0000
  | 5, 10 => 0xf0f0f0f000000000f0f0f0fffffccccffffccccffff0000ffff0000ffffffffcccc0000ffffffffcccc0000ffffff00ffffff00ff00ff00ff00ff00cccccc00cccccc00cccc0000cccc0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00fc00ff00fc00ff00fc00ff00fc00f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
  | 5, 11 => 0xffff0000ffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff000f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffffffff0000000033333333ffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000ffff0000fcfc0000ffff0000fcfc0000ffffffffffffffffffffaaaaffffaaaa
  | 5, 12 => 0xf0f00000f0f0f0f0f0f0f0f0f0fffffaaaaffff8888ffffaaaaffff8888eeeeaaaa00000000eeeeaaaa00000000ffff00000f0f0000ffff00000f0f0000ff88ff88ff88ff88ff88ff88ff88ff88ff00c000ff00c000ff00c000ff00c0000000000000000000ffffffffccccccccf000f000f000f000f0f0f0f0f0f0f0f0
  | 5, 13 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff000f0f0f0f0f0f0f0f0f0fffff0f0fffff00000000aaaaaaaa00000000aaaaaaaa333333333300330033333333330033003300330033003300ff00ff00ff00ff00cccccccccccccccceeeeeeeeeeeeeeeecccccccccccccccc8800880088008800
  | 5, 14 => 0xffffffff00000000fffff0f00000000000ff00ff33ff33ff00ff00ff33ff33ffffff5555ffff555500000000000000003377337733773377337733773377337700000000ffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00
  | 5, 15 => 0xffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0ffffffffffffffff8888888888888888ccccccccccccccccc000c000c000c000ff00ff00aa00aa00ff00ff00aa00aa00ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f00000f0fffff0f0fffff0f0fffff0f0fffff
  | 6, 0 => 0xccccccccccccccccddddddddddddddddff00ff00ffffffffff00ff00fffffffffff0f0f0fff0f0f0f0f0f0f0f0f0f0f055555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafaffccffcc00000000ffccffcc00000000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff
  | 6, 1 => 0xff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfaaaaffffaaaaffffaaaaffffaaaaffffcccccccccc88cc88cccccccccc88cc8800ff00ff00ff00ff0000000000000000ffffaaaaffffaaaaffffaaaa0000000000000000555555550000000055555555cccccc00cccccc00cc00cc00cc00cc00
  | 6, 2 => 0xffffffff00000000ffaaffaa00000000aaaaaaaaffffffff0000000000000000ffffaaaaffffaaaaffffaa00ffffaa00cccccccccccccccc8080808080808080ffffffff00000000ffffcccc000000000000000000000000ffffffff00000000ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ff
  | 6, 3 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbfafaaaaaaaaaaaaafafaaaaaaaaaaaaa000f000f000f000f000f000f000f000ffffffffff0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccc0c0ccccc0c0cc88cc88cc88cc88cc00cc00cc00cc00ff00ff00ff00ff00ff00ff00ffffffffffffffff00000000fafafafa00000000
  | 6, 4 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffcccccccccccccc00005555555555550000555555555555aaaaaaaaffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff33
  | 6, 5 => 0x5055555050555550505555505055555ffff00aaffff00aaffff00aaffff00aaffaaffaaffaaffaaff00ff00ff00ff00aaaaaaaa00000000a0a0a0a000000000cceecceecceecceecceecceecceecceeccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000
  | 6, 6 => 0xff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f033003300330033000000000000000000ffffffffffffffffffccffccffccffcccccccccc000000000000000000000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000
  | 6, 7 => 0xfffffffffcfcfcfc0000000000000000fafaaaaa00000000fafaaaaa00000000ff000000ff0000000000000000000000ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 6, 8 => 0xaaaaaaaa88888888aaaaaaaa000000000000ffff0000ffffffffffffffffffff55555555444444445555555544444444ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ffccff00ffccff00ffccff00ffccff00ffff0000ffcc0000ffff0000ffcc0000fa00fa00fa00fa00fa00fa00fa00fa00
  | 6, 9 => 0xff00ff00ff00ff00ff00ff00aa00aa0033333f3f33333f3f33333f3f33333f3fffffff00ffffff00ffff0000ffff0000ffaaaaaa00000000ffaaaaaa0000000033333333333333333f3f3f3f3f3f3f3f00005555000055550000ffff0000ffffccddccddccddccddccddccddccddccddffffffffffffff000000000000000000
  | 6, 10 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffaaaaffffaaaaffffa0a0ffffa0a0aa00aaaaaa00aaaaaa00aaaaaa00aaaaff00ff00f000f000ff00ff00f000f00033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff00000000000000000000000f0f0f0f0f0f0f0fffffffff00000000f0f0000000000000
  | 6, 11 => 0xccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff000000000f0f0f0fffffffff0f0f0f0ffffffffff0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaaffffffffff00ff00ff00ff00aa00aa00aa00aa00
  | 6, 12 => 0xff00ff00ff00ff00fa00fa00fa00fa00ccccc0c0ccccc0c000000000000000000f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c000ff00cc00ff00cc00ff00cc00ff00cc0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00
  | 6, 13 => 0xaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a333333ff333333ff333333ff333333ff0000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafcccc0000cccc00000000000000000000fffffffffff0fff0fffffffffff0fff0ffffffffffffaaaaffffffffffffaaaa
  | 6, 14 => 0xaaaaaaaa00000000aaaa000000000000eeeeeeeeeeeeeeee0000000000000000ffff0000ffff0000fafa0000fafa00000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f000ff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc0000
  | 6, 15 => 0xffaaaaaaffaaaaaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaa00ff33ff00ff33ff00ff33ff00ff33ff33303330333033303330333033303330ffffffffffffcccc0000000000000000cccccc00cccccc000000000000000000
  | 7, 0 => 0xf0a0f000f0a0f000f0a0f000f0a0f000ffffccccccccccccccccccccccccccccff00ff00ff33ff33ff00ff00ff33ff33ffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccfaaaaaaaa88888888000000000000000000550055005500550055005500550055ffff555500000000ffff555500000000
  | 7, 1 => 0xffffffffffffffff3333333333333333cc88cc88cc88cc88000000000000000033333333ffffffff33333333ffffffffeeeeaaaaeeeeaaaacccc0000cccc0000aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaff03ff03ff03ff03ff03ff03ff03ff030000000033333333ffffffffffffffff
  | 7, 2 => 0x55555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500005555000000000000555500000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaaffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000
  | 7, 3 => 0xcccccccccccccccc888800008888000000ff00ff00ff00ff00f000f000f000f05555555500000000ffffffff00000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0
  | 7, 4 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eecceecceecceecceecceecceecceeccffffffffffffffffaaaaaaaa00000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0cccc000000000000cccc000000000000fafafafaaaaaaaaafafafafaaaaaaaaaffffaa00ffffaa00ffffaa00ffffaa00f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3
  | 7, 5 => 0xffccffccffccffcc0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 7, 6 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f044444444444444444444444444444444ffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffccccccccccccccccccccf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffaaffaaffaaffaa0000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0
  | 7, 7 => 0xfefefefefefefefefefefefefefefefeffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffccffccffffffffffccffccffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 7, 8 => 0xfafafafa00000000fafafafa00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcffffffffaaaaaaaaffffffff00000000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 7, 9 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaafff0fff000000000fff0fff000000000f0f0f0f0f0f00000f0f0f0f0f0f00000
  | 7, 10 => 0xffffffffffffff00ffffffffffffff0055005500550055005500550055005500cccccccccccc0000cccccccccccc0000ffccffccffccffccccccccccccccccccfafafafafafafafa0000000000000000fcfcfcfc00000000fcfcfcfc00000000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc
  | 7, 11 => 0xffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0fafafafafafafafaaaaaaaaaaaaaaaaafffffff0fffffff0fffffff0fffffff0fcfcfcfcfcfcfcfcccccccccccccccccfffffffff0f00000fffffffff0f0000050505050505050505050505050505050
  | 7, 12 => 0xc0c0c0c000000000c0c0c0c000000000ececececececececececececececececf0f0f0f0000000000000000000000000fafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f055550000555500005555000055550000ffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888
  | 7, 13 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000f0f00000ffff0000f0f00000c0c00000c0c00000c0c00000c0c00000faf0faf0faf0faf0faf0faf0faf0faf0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000
  | 7, 14 => 0xcccccccc88888888cccccccc88888888fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffffffa0a0a0a0a0a0a0a0ff00ff00000000000000000000000000ffffffff00000000aaaaaaaa00000000ffaaff00ffaaff00ffaaff00ffaaff00fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000
  | 7, 15 => 0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000f0f00000f0f000000000000000000000fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0eeeeeeeeeeeeeeeecccccccccccccccc
  | 8, 0 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x400201401c0328000060080500440000140a00a00880140980102403140000302204006200001e0380680c40000140580a01280200280100e01940000300a004022000006008008004
  | 5, 0, 0 => 0x80501e03e0314000030480280680c500000c0282303c03140000300a0041100c500000c010010180554000030420280f00c50000141000a03e0314000030040040f00c500000c0281d01403140001c00a05805009500000c0080d03603140000300a0040d00c5000064018020140314000030040340c00c50100140980102e031804016004028038156
  | 5, 0, 1 => 0xc0b00a0620014000290060080501e500000c0280106003140000505e0280f00c500000c0281605c00140002d0060080080c500000c0280103c03140000300a0800800c500000c1600a05603140282a0020480600660000a4018050400294000030040a00680c500000c0282701403140400201407806007600000c0281604c0014000030040281280c5
  | 5, 0, 2 => 0xc0b00201400140000802c0e806839500003c0100101a0314000030700581300c500000c0280e01a0314000190060140080c50100140b00100e05580403700402806006600000c0100101a03140000300a0801300c50000201b00a01a01d40000501e0d40500c500000c0283403c03140000501e0040f00c500000c0b033056031400008004028190065
  | 5, 0, 3 => 0xc0100a01a0f94000050020780f80c500000c2180101a03140000300a02c0500c500003c2100a01a0314040020140340384160000a82000101a0314000030400281880c500000c0280a07e0314000050280280683e50000201e80e01a0314000290060140e80a500000c0282005c0314000030040280600650000f01080a03c0314000030040ec0680c5
  | 5, 0, 4 => 0x142500a01a0254000030040280d00c500000c0282001400140000300a0580500050000141780a01a1054000080920040f00c500000c0100a0900314000030400080500c500003c0b00a08e0314000020020340f80c500000c2104601a03140000802c1140680750100140081e01801d8000030140780d80c500000c0101e05c03140000f02c028220155
  | 5, 0, 5 => 0xa40180200203540000300a1482580c500000c0280101a1454000030a00280f00c50100dc0280101801980004909e0280684e50100140b00a00e0198000030700580500050000140781601400140000800a00419006500000c028160140114000290060140081e500000c0b04608e0314000030040042680c500000c0b04c0960314000030400440500c5
  | 5, 0, 6 => 0xc0280101a0f940000300a0780c00c50000a80b00a00e0554000030040280f00c50000dc1500103c0314040050020340384160000140b00a03e0014000030700800500c50000dc1502701403140000f02c02806839500000c2b00101a0314000550060140b00a500000c0282001403140000300a00406006500000c028160020014000050a814c0b84e5
  | 5, 0, 7 => 0x80480280683250000142d00a02e13940000300a0042400c500000c0282000203140000800400419015500003c0b05901a03140000300a1600500c500000c0280a0ae00140000f0040280f00c500a04c0b00a0240318000030020781880c50000a80700d02403140001900a0500500c5
  | 6, 0, 0 => 0x200280103c05c30b0000100141386002e03180000300a17c0500d018c0001480800a08c0f01760000a40181601403418b00000a13c0080d02e13980005e09e0280681709cc0000180502c1740680c60100580100a01a03003b80001010c0080d02e0318000080b80140081e018c000018020140340f00c60000a80b00a08e04806300005a00c028160020318000290100140082202ec0000405b0020780b80c6
  | 6, 0, 1 => 0x143280a02e1040330000060140b03301a0318000050a412c0b868018c0000281601405c3600c60000200280103c1ac063000010004350170620318000080920580500c02ac000018160040282680c60000203481e02e0c4063000010014008300c80318000050020340b8680a2c000040050020783380c60001780b00a0cc05c27300000a1940500d0c810580000800a02831817018c000040050021880b80c6
  | 6, 0, 2 => 0x20028270140480630000520200287701405d80000800a004068760a2c000028750e80340b8736000020018050020780630000100140081e0181c980000800a0580503200cc000040050680783200c6006014150160140300ab80005200c0281601407980000800a0040f071018c0003800300a05805000600000c028160141bc0630000060080500d0ae03180000300a0580506e018c0000186d02c0280680c6
  | 6, 0, 3 => 0xa40180502c0280ab0000060140b00101a0318000030bc0580500d018c0000180502c1f80680c60000200f0170300c406300000a13c0500d0c813980000502c1e43301709cc0000400a03c05c3e80c60000200280d02e1f006300000a1ec0080d02e14580000300a0580507a018c000018020020340b80c60000142787901a05c2730000920580500d0d00318000080e00080501e018c0003c00302c1180680c6
  | 6, 0, 4 => 0x200288701403420b0000102180280103c03180000800a05805085064c0201b80502c0280600670000b40281601407c06300000a2100500d02e03180000500205c3400c00cc0001480800a09c0501760000200288301a05c0630000100140081e10403180000800a20406817018c000040050580280b88060000203800503c06006300000a0580501f0fe0318000050ca0280b84d082c0000405c0040040680c6
  | 6, 0, 5 => 0xa40400503a0040bb0000101c00081e06203180000800a05c24018018c000040050022300b80c600022c0284f0140340bb0000100143a04702e03180000800a05805017000c0000180502c0284500c60000140b02f01403406300000a1940f01705c03180001c0060140b00a018c0000402101405c0600660000200280e01a1900630000060140b00a01a14580000800a2240f017018c000040051100cc0b80c6
  | 6, 0, 6 => 0xc0281606803406300000a03c0b00101a03180007000a1940501e018c0000281612a05c27015600000c0281601a25006300001000c0100101a0318000051260280f017018c0000284f0141980b84e6000020028160142480ab0000ca0280f0170620318000290100140081e122c000040050020780900c60000200280a02e2400630000100144781e02e0318000290060580100a01ac0004700502c2340680c6
  | 6, 0, 7 => 0x200289c03c05c0630000060140b00a1360318000080e001400848018c000040050022680b80c60000143280a01a04820b00000a13c0501709a13980009900a0580500d018c0000400502c0cc0b88060000140501e02e26006300000a1ec0500d0c814580000800205c24031018c0000180502c1e40680c60000200280112e05c06300000a13c0500d09c1c980000800a2580f017018c0000400504605c060066
  | 6, 0, 8 => 0x205180101a05c0630000100140701709a03180000300a0580500c00cc000040050022880b80c60000140b00a01a07c0630000100d80500d14211180000800a058068a0018c000040700040340c00c600000c0281607603406300000a1940501709003180009f0060140080d018c0001680300a0282b80c60000200281d13c05c0630000520200280103c05d80000800a0040f09d018c000040050020c00900c6
  | 6, 0, 9 => 0x60140b00a11a0300ab8000520200280106005d8000290100140e80a0c8c000040430020340b85160000200280a01a2a00630000100140085302e03180000800a00406851122c0000404214e0340b80c60100140100a0240300338000100142a01e02e03180000800a0d00f012018c000040700020340d80c600000c2b01601403406300014c03c0b00a01a03180000802c0280b8a5018c000040051480780b80c6
  | 6, 0, 10 => 0xc028160141980630000100140b00a00e05580000800a0581703202ac000040050a412c0609160000a80b00a01a2b80630000100140081e15a0318000370540580682e018c0000400503a05c1700c6000020028ac03c05c06300000a0780b8180d003180000802c11406844122c000558050020780900c600000c0284f014034063000010014008aa0240318000a900a0040f01709cc0000403700a0040f00c6
  | 6, 0, 11 => 0xc028160142140630000100140080d02e14580000502c0340b8b8018c0000402103c05c1700c60000143d80a01a1445bb00002c1d45380d02e1cd8000050f60280b84d0a2c0000180502c2d80687360002d41b82a02c02806300000a13c0500d0241398000290100141a01e02ec000040050020785a00c60000200b00a01a05c59b0001640145881e02e0318000081600580500d00ec000040af0020340b80c6
  | 6, 0, 12 => 0xc028be0020340630000e00140081e0d003180000800a00406832082c000040050a412c0b80c6000020380020020780630000101c00281d0140318000081600040f017088c0000081e02e0c43400c60002f40400503a0280630000060140b00a09a03180000802c29c5e017018c000040160140c41901560001c0018050400280630000102ec008ba02e03180000300a2e40501e018c0000401d01405c1880c6
  | 6, 0, 13 => 0xdc0b00a01a30c0630000780581080a01a03180400502c02806807082e0000284f0140344e84e60000200280102e3080630000101c01080a03c03180002905a00c02816014c000040050020786080c60000200280101a05c60300017e0140080d02e13980000808600406864018c0000400504405c0c00c600000c0280a01a15c0630000060140100101a03180000800a0040b84e00cc0000400501c0340900c6
  | 6, 0, 14 => 0x141e016014034063000010004110170620318000290100140e8cc02ec0000286501432c0b84160000140b0ca02e3240ab0000103202180101a03180000500205c24068018c000040050020786380c60000200100a03c3180630000100140080c00c24580000807005862817018c0001b82a02c0280f00c600000c0b00d05c0c40630000100f40280103c0318040050020780b80c072e000040051880780b80c6
  | 6, 0, 15 => 0x100dc0280101a03020b80000a03c0b00a09a031800008004004068ad018c0a80b00a02e13822015700a0a80b0010240300ab80000a1ec0500d02414580000300a0580500d07cc0000407000a0041100c60000201080a02e12006300001008c0f0170620318000080e00080080c02ac0001480800a0380681760000201b80200203406300000000c0280103c03140000802c29c23817018c000028cd0020780b80c6
  | 6, 1, 0 => 0xc0281601435006300001034c1080a03c03180000800a00469017018c0001b82a02c0280601560000140780a01a15c0630000100140080d02e18580000800a08005017018c0000400500205c060066000020028d10140340bb00000a0586800d02e03180000300a0580f02e018c0000400500205c060cf60000a40400519c0280bb00001016c0080d02e0318000080e00900500d018c0000407000a08c0f00c6
  | 6, 1, 1 => 0x20028011b605c0630000060140b02e0180558000290100140e80a024c000028160143680680c60000a40180502c02806b0000540580500d1b20318000080e000805025018c000018051b00342b80c600035c028160140340630000060140b0d601a03180007000400406868018c0000404300205c2680c60000200282302e120063000010014290171aa03180000302c0280f031018c000380030040280f00c6
  | 6, 1, 2 => 0x205800e01a05c223000010014070bc02e03180000300a05805048018c000028160141a0190156000020028010d405c06300000a074050170d003180000300a0581000a018c000040050d20780b80c60000200b0020140c80ab0000103780501e02e03180000502c0040681f018c0000400504e05c1700c6000020028011ba05c0630001b80a40400500205d80000807a0080080d018c0000401608c0341c8916
  | 6, 1, 3 => 0x201380a02e0c40630000420280f0170d003180000f02c0280682b018c0200281302c0280b80c70000140b0750dc05c39b0000060142100a01a0318000081c60280f017088c000040050020787100c6000000018020020340628000060580503101805580000300a05805017000c0000402a01c0340b80c6000384028160140340bb0000060580500d1c003180000800a37c06817018c000150020140780900c6
  | 6, 1, 4 => 0x20028011d605c0630000100147501e02e03180000800a0780b8e9018c000018160140347400c6000020028161ce03439b0000101c00282701403180000302c0080682e018c0000400503c06006091600000c0281601406806300000a0580500d1cc03180002d0060140b026018c0007280502c02806809600000c0280101a03020b0000061b40500d0ae03180002a02c16406812018c0007200502c0280b8806
  | 6, 1, 5 => 0xc028160021340630000060147880a01a0318000050020880b868018c0000401608a034508446000020028010c404806300806e0580100a018055c0000800a0040f0f0122c0000180502c028068ef60000a40280f02c02806b0001dc0140b00a01a0318000ed0060140080d018c000040430020340900c6000020028ec09605c06300800a0580080d01801dc0000302c0280681b018c000018050020340f00c6
  | 6, 1, 6 => 0xa4040430020340bb00001000c028160140018000080700b005017018c000040051ea0280b80c600000c0280101a15c0630000060140b00a19603180000800a0780b818018c0001480800a0040f064600000c580160140342230000100040f03101824580000300a0580500c000c0000282303c05c3400c60000a4040050023d00bb0000103cc0100a02e0318000051e40280b84e02ac0000400502c028048156
  | 6, 1, 7 => 0x202481600203406300000a1940681705c10580000800a0042400c122c0000400506005c0c00c60002f4040050020780630000101c01600a0560318000080020780b831018c000328210140780b80c6000020028010441d80630000060580100a03c03180000800a0047c81e018c0000180502c0287c00c60000142107501a05c06300000a1940501e01824580000800a0040f0f7018c0007b00501e0580500c6
  | 6, 1, 8 => 0x1940500d02e0c420b0000100148181e02e03180000800a4080b80c202c0000190002c0280680c60000201e8420140340630000100147f81e02e03180000800a0047f017018c000028650140780b80c6000014050fd03c05c0630000060140b02601a03180000300a05805047018c0000284f0a80340b84e6000020380050020780630000060140b0fc0140318000160140340b8fb018c000040051f43ac0b80c6
  | 6, 1, 9 => 0xdc668160140340630000060140b00a04403180000800a14825864018c0000403802c0cc0b80c6000020380050020c00630000100580510602e03180000800a0588280d064c000018160040280601560001c00286501403420b00000a1ec050170a241180000800a0040b848018c0000287b0140880b85160000143282303c05c0630000100041801706203180000512602806817082c00004005002034320516
  | 6, 1, 10 => 0x143280a03c05c20b0002160200281601405580000800a0580510a064c0000407002c0cc1580c60000200280103c05c4030000100d00f01706203180000502c0282681f018c0000403d02c0282201560000143280a03c4240630000bc0580501709c0558000050144200681709cc0005302a04e0280b80c60000141380a02e1a006300020e0a80080d02e0318000290101c00100a03cc0000280a01a05c4c0416
  | 6, 1, 11 => 0x143d91001a05c28b0000100140e80a0182458000030920580500d018c0200280f02c0280601570000140b07508e05c06300019a0580501708805580000800a00487817018c0000280a01a15c0f80c60000142780d02e0b827300019a0580510e02e11180000821a0580500d064c0000407000a0d00f00c60000b40180502c0b806300005200c0281600203580010c0060140b00a018c000040050022300900c6
  | 6, 1, 12 => 0x200280101a1445bb0000100140081709a14580000800a0043200c00cc000040021fe0340b80c60001c00284f0140342730000100840501e0182458000051100288a017100c0000180502c4400680c60000200283402e12006300009e0280681706213980011301001400817018c000040052240280b80c60000203800200203406300000a0040f06801824580002d00605805031018c00004005002078061116
  | 6, 1, 13 => 0x140b07902e1380ab0000100140b00a06405580000801c0340b831018c0000400502c0280691860000dc150160140340630000100140e80a02e03180000800a45c0f01722cc0000403d02c0282380c6000020028160144381930000100080501e0180c980000300a08005017018c0000400502c454068ef60000a4040050020780930000520200280a02e2418000cd06c02806817088c0000286501405c208156
  | 6, 1, 14 => 0x60140b00a1940300ab8000100840501e02e03180000800a0041100c122c000028650140788f80c60004780400500207806300000a13c0501e02e1398000080e00140700d018c000018050141342b80c600000c280160140340630000060148e80a03c03180000502c0280691c018c000040162360340b80c60004680b00a01a05c06300014c0a80081e02e0318000050020780b868018c0000180502c028069196
  | 6, 1, 15 => 0x200280e03c05c0630000100141b00a01a0c980000804208c0f017018c0000400524a0789200c600000c0281601a0b8063000010014008172460318000290100140e89e02ec000040052440040f00c60001240781601403406300001e0580500d01811180000800a08c0f00c122c0000280103c4843400c60000143d80d02e0b828b0000100140b01724003180000808600411017018c0001489900a0580500d6
  | 6, 2, 0 => 0x1c00287b01403428b0000101240500d0ae03180000800a40825817018c0000400500205c0610460000200280104405c06300016a00c0281601403180000800a09c62817018c0003d80a01a05c1885160000a4028160140340fb0000100140081e0ec03180000800a4a40081e018c0000280106005c3400c60000149400a03c05c06300000a49c0f0170d00318000080920580504d018c0000400524c078060916
  | 6, 2, 1 => 0x20380020140300330000100142904b02403180000800a4980f017018c000040700040ec0680c600000c0288801403406300000a0d00f0170d003180000800a0580512c122c0000b12b01429c0680c6000020018050400280630000100140081e25403180000509e0280b84e02ac0000400500203409051600000c0281620a0340630000100141181e02e0318000080f00581d00d018c000018160140341880c6
  | 6, 2, 2 => 0x140781601a0b80630000060140b00a03c03180000800a0580512f25cc0000280a01a05c9684e6000020028540a605c0630000064340b00a01a03180000300a0580504e02ac0000400501c05c0601560000143d80a03c05c28b00000a0589580a01a0318000030040280f017018c014150160140480600670000143280103c05c0630000060140b00a2140318000050023f40f017018c0001480800a0740b82e6
  | 6, 2, 3 => 0xc028160144cc0630000100143b80a02e0318000290101c00281d014c000990050f60280681760000200293103c05c06300017a0a40400503a0298000290060140b00a09ac0000400503c1900c00c60000147900a01a05c27300000000c0281601400140000300a0580500902ac0001480803a0280b83160000200280126005c0630000100140081e18c0318000080b80080501e018c0001680302c0080500c6
  | 6, 2, 4 => 0x143d80a02e1440ab0000100140081e27403180002d0060140b00a000c0000404301a05c0c00c600000c0281601403440300005200c0280a01a15d80000800a4e40081e018c000078160140341880c6000014150270140480630000100580500d27003180000800a09c0500c122c0000180526e0580500c60100140081e02e0309b38000100149a84b02e03180000300a0589a00d018c0001480800a148258176
  | 6, 2, 5 => 0x20018020140780630000100141380a02e03180013c0060580502b018c000148080920580500d60001c0018050020780630000100140b13b02e03180000300a2e40080d018c0000401614e0347b873600000c028160140300ab0000100840501e23e03180000800a0040900c00cc0000400103c1901880c600000c0281601443806300000a038068170d003180000300a05805030018c0200282a00205c060067
  | 6, 2, 6 => 0x20028010c81200630000060140b00a28a03180000800a058a200d02ec0000400103c0c43380c60000143d80a03c05c30b000010028a181e02e03180000800a05805017284c000040700860040680c60000140500d02e50428b00000a5000500d02e13980000800a45c0f0170e6c0000400501c4fc0b80c60000143280a03c19006300000a03c0b00a03c03180000527c0280f01709cc0009e80800a058050326
  | 6, 2, 7 => 0x140b07501a05c1cb0000060142500a01a0318000080860040f017018c0000282a0020780900c60000200280103c03048b0001521240b00a01a139800008004004068c6018c0000400502c00419015600000c0b00201403406300006e0a80b00101a03180000800a07400817018c0000400500251c0f00c60000200282303c47c0630000060140b00a28c0558000290100140081700cc0000180506c0280680c6
  | 6, 2, 8 => 0x201b83601403406300006e0a80b00a11403180000800a004a5817018c0000180502c02806800600000c0281601a0600630000060140507401a03180000501e0580500c02ac000040700140780d80c60000205380103c05c0630001b80200294a01405d8000080420040f017018c0000180502c5240680c60000203800203c0b80630000100140500d02e52180009f00a0500500d018c0000400514805c060066
  | 6, 2, 9 => 0x1941080a01a05c20b0000520140e80a02e1a18000cd02c11406817088c0000403d02c0280683960000203804208c0340630000100140083001824580000800a0580514d02ec0000400501c0346300c600000c0280a1f015c0630000100140b00a29803180000800a0040f017018c000028650140342089160000201c02701405c06300000a1ec0500d0ec1458000190060140b00a018c000018050f60280f00c6
  | 6, 2, 10 => 0x200281e0240600630000100141a01e01824580000800a004a9952018c0000400510e0280f00c600003c0b00201403406300000a0580515102e0318000081e601400817018c000040050020789080c60000200080d02e5400630000060580080d0620318000080860040b80c02ac000380030040040680c60000200281601453c0ab0000102bc0501e02e03180403700a0580080c02ae0000180529c0280680c6
  | 6, 2, 11 => 0xc028160140c80ab000010014ac81e02e03180000500207832068018c000040050025600b80660000200500d02e55c0630000100140081e2ac0318000080e000805048018c0000400503c05caa80c60000200280106005c0630000100140081701855180000800a07405064018c0000400524e0780b80c60000200280102e1448230000100140082202e1458000050ca02806817082c0000280a1fa0340b8416
  | 6, 2, 12 => 0xc028160b2034063000086004068170d003180000800a1000080d018c000040210140783200c60000203800502c0280030000540080080d02403180000302c1300500d018c00004070002078ae00c600000c02816002078063000010014050172b603180000800a0582280d064c0001501601405cad01560001246681601403406300013e00c0100a01a0318000050ca08c06817082c000018050040280f00c6
  | 6, 2, 13 => 0x201b8020140780630002be00c028160140318000000060141000a018a000040050b40280b80c60000200280115405c0630000100140b00d02e5798000050ca02806909082c000040051f40780b80c60000a40400503c05c0c30000100e00081e02e03180000509e0280684e122c0009e80300a0580500c600a0a80080d02403020b800010014258172ba03180000800a0d00f017018c0000400103c0481880c6
  | 6, 2, 14 => 0xc028160020300ab00005a00c0281601403180000800a004b201e018c000040050460783200c600000cb18160140340630000100140700d0182458000080040280f0ad018c0000281601a0b80f80c600000c028160141fc0630000101c00100109a0318000080e00582604b018c000040050020883200c6000014b101601405c2730000105840280101a0318000050ca0280f012018c000040052c0028068326
  | 6, 2, 15 => 0x200281d19805c06300006e0a80b00a09a0318000160140341881f018c000018050280280f00c60000a40407000a0040f30000100144081701805580000800a09c00817018c0005e8290100140081e60000205380e01a05c0630000101c00b04608e03180000509e0280681709cc0000180502c028b280c60000200280102412006300005a00c028200140318000290100040f017062c000040430020343b00c6
  | 6, 3, 0 => 0x143d80a01a14448b0000520200280102e12180000800a33805017018c0000400501415c1901560000140b00a01a05cb330000100140681703014580003705402806857018c000380020140783400c60000200100a01a0c820b0000541000b00a01a03180000800a03806817018c0002482a02c0280680c60000200094303c05c0630000520143280a03c05d80000804202806841122c000040050020788f80c6
  | 6, 3, 1 => 0x200280d02e5ac0630000060142900a01a03180000800a0040b96a018c0000288301a05c3400c600000c0281601409406300000a0580501e03e03180000800a004b4817018c000028650140348f841600000c218160140340630000060140b04d05c03180000300a0580500c2d0c0000403d0040280f00c600059c0280122805c0630000060148e80a01a10580000302c0080080d018c0002187b0140340b8516
  | 6, 3, 2 => 0x143d80a01a05c28b0002180a40180502c0298000050140340b96f018c000000030040280f00c5000020b700a01a05c0630000100040681706214580000300a03417057018c000018050140040f00c60000b40183802c0280630000060580516d01a03180000800a2e40500d232c0000403d02c1640680c60000e00b00a22805c403000006058050a701a03180000302c0840500d018c0000401601a05cb600c6
  | 6, 3, 3 => 0x10014150160140c80ab8000105ccb901e02e03180002a02c0280680c00ec0000180502c5c42580c600000c028160140340630000541080500d0240318000080a412c0b831018c0201b8020140340604170000202f00103c05c0630000100140081e1420318000080e00140080d0a2c00004005002078060326000020380500140780630000060140b00a01a4b980000302c02826831018c000b800502c0280680c6
  | 6, 3, 4 => 0xa40407000400406b0000060140b02301a0318000050f60280b84e00cc0000404902c0341700c6000020ba00101a05c06300000a0582e91402e2018000dc01001400817018c0000280103c0483400c60100140b00a03c03003b8000520200281d0142458000080e00142904b018c0000180a01a15c1880c600000c0281608a0340630000100141380a0c803180000300a0800500d018c0000400503a0280900c6
  | 6, 3, 5 => 0x200297b03c05c0630002f40143280a01a05d80000800a5e40f017018c0000400502e0600600660000200100a01a5e048b00000a1940080d02e1058000050023f406817082c0000180502c0a00680c6000020029770140780630000100840501e02403180000800a0280b976018c0000405c00a09c0500c60000200280103c05c28b0002ea0580501709c0558000290100148900a02ec0000281601407c060156
  | 6, 3, 6 => 0x200280130005c0630000100140082202403180000800a5fc25817018c000bf0030040280680c60000143a80103c05c0630000105f40b00a01a05d80002900a0040f0170d0c0201500200205c06015700000c0280a03c15c0630000100dc0b04501a0318001320100140080d02ec0002f0160f20340b84e60000a41b82a02c02806b0000520200281d01405d80002d00a0580517c018c000018052c00280680c6
  | 6, 3, 7 => 0xc029840140780630000100d80500d0882458000030700580500d018c0000400500205c28815600000c0282c0140340630000060140b18301a03180016700a004c1017018c0000404902c0282701560000200b0a701a1cc48b00001010c0080d01824580000800a148c0817018c000040050460780900c60000200081706203003300000a03c0b00a01a0318000290100840501e02ec0000b0020140340f80c6
  | 6, 3, 8 => 0xa80b00a30c0340630000100580500d30a03180000502c1d40b87302ac000018020140340604160000143280a02e0300330000100080080d0180c980000300a0040f017018c000040700ac0040680c60000200280103c19006300005200c0281601a0b980000800a0047a017018c0000407000a0800500c60000202481601407806300000a1ec0500d02e1858000080e00140080c00cc000018020140040680c6
  | 6, 3, 9 => 0x300a0282b80c02ac0003c00f02c0280680c60000201080a01a47c20b0000060140b0d801a03180000830e0280f017018c0000284f01414c0b84e6
  | 7, 0, 0 => 0x20ba8160140340b80c70000200180502c0282680c70006207200502c0280b80c7000020028012b00780b80c7000000040430020340b80c60000208e8210140780b80c70000200281616c05c2687370002a4028160020340b84e7000020028160141340607270000203800502c0040601570002a42f0160140340b84e70000201b80502c0040680c70001c0018160140341880c70000200281603c1901700c70000200b00d05c0c43380c70000201687000a0580500c7
  | 7, 0, 1 => 0x5e8040050020340b80c7000020028160020345680c70000200280a01a1c42b80c7000020c600502c0289780c70000200293902c0280f00c70002980180502c0280680c70000200281601462c0b80c7000020028161580340b80c700000c028160140340900c70000140b00d02e0603400c70000200281601405cc501570000200281613c0340b80c70000140507401a05c3400c70000200280a0cc05c2b80c70000203680a01a05cc480c70002ac028160020340900c7
  | 7, 0, 2 => 0x202181601a05c1700c7000020028160140789d00c7000020028b601a05c2b87370000200280a01a15c0607270000141501601a0481700c70000200281601a0b80609170000200281602e0b80616870000a4028160141d40681770000140b06501405c0601570000205d8020140340b80c7000020028160146400b80c7000020c780502c0280680c70000143d80a03c05c3400c70000200281631c05c1700c70000200291d01a05c170417000020028160146340b80c7
  | 7, 0, 3 => 0x200280132a0340b80c70000200280a02e2142b80c7000020430160140345680c7000020028160020345a00c70000200281601405cca00c7000020028010560780b80c70000200281601464c0b80c70000140b00a01a048c900c70000200281604a05c1700c7000020028160140340b9197000020028160760340900c70002c8028161620340b80c7000020018050140342b80c70100141501601405c0600680000a40400502c0340b89470000200281601405cc880c7
  | 7, 0, 4 => 0x200b02101a05c1700c70000200281609812c0b80c7000660028160140340b80c70000200281632e0340b80c7000020028160146580900c70000200280a03c05c0c00c70000140b00a01a1d83400c70000140b1290140343400c7000020028160140480600670000a40400502c0d0068177000020028be00205c2680c70000200291d0140780b80c7000014050f802e15c3400c70000200285201a05c1700c70002a4040050020780b80c70000200b00a03c1901880c7
  | 7, 0, 5 => 0x2d40282a02c0280900c700002002816014034cd80c70000205a80502c0280609170000208e80a01a05c188417000020cd00502c0280680c70000200281601431806015700000c028161720280680c70000200280103c05c1700c70000a40400502c1e40681770000201b80502c0284500c70000205d8160140ac0b80c7000020028160f20344e80c70000200b0a701a05c1700c70000200280a02e1342b80c70000200b00a01a6641880c70000200280200205c2680c7
  | 7, 0, 6 => 0x20580160020340b8447000020029a3002034d100c70000200b00a02e0c40616870000140b00a01a6843400c7000020028d801a1902b80c70000200281608c11c0b80c70004301480800a0580b82e70000200281601454ccf00c70000580080d02e0c43400c7000020028163400340b80c70001c00180502c0280f00c70000140b00a33e6783400c7000020028160b205c060157000020ce80502c0280680c700002058016014034508447000020028163384540680c7
  | 7, 0, 7 => 0x2002816014034d480c70000203800523a0280684170000200281601405cd400c70000200281601469c0b80c7000020380160040040680c7000298150160140349500c70000200280101a6980b80c70000a40400502c0280686470000200b00a01a6941880c70000140b00a01a4a83400c70000a80b00a01a0481880c70000200b00a01a0c40609170000200b00a14e0347b80c70000200b01709a0b81880c70000200291d0460780b80c70006900400502c0280b80c7
  | 7, 0, 8 => 0x203800502c028061687000020029af0140340b84170000200281601a05c1700c70000200281635c05c1700c7000020d68051720280680c70000202900a01a05c1880c70000200284f0140340900c70001c0028160020343400c70000200281600232c0b80c70003b4040050020340b85170000200b00a01a05cd600c7000020028160c80b80601570000200b00a04a05c1880c700002002816014034d580c70000a40180502c028068177000020028160146a80b80c7
  | 7, 0, 9 => 0x200681705c15c1880c70000200500103c05c1880c70000a40400503a0280681770000203800502c0281280c70000200280101a05cc480c70000200293902c0280601570000200282a04e0280b80c70006c40400502c2d806817700000c02816014034be00c70000204300502c0282680c70000203804302c0280680c7000020028880140340609170002c8028161940340b80c70000203800502c1341700c700000c028162e20280680c7000020028160146c00b8157
  | 7, 0, 10 => 0x203801601429c0680c7000020028160141902400c70004301480802c0280b8317000020380160420280680c70000200281601a6d01700c70000200281601a05cd980c70000200280a22e0780b80c70000200280103c05ccf00c70000200b00a03c0c43380c7000020028160141980900c70000a40405c00a0580500d70000a40400502c0ec068177000020028160020346080c7000020380050a40280680c700002002816014034d900c70000200287b0140880b80c7
  | 7, 0, 11 => 0x200281601a4841700c70000203800501a0b82b80c7000020028160023e00b80c70000205a80502c0280b80c7000020380050140040f00c7000020029b80140780b80c7000020380160145b40680c7000020029b70140340b80c70004300400502c0280b81570000201e80502c0040680c70100140b00101a05c060398000020028161880340b80c70006d80180502c0280680c7000020028160144e8060157000020029b50140340b80c70000a40400502c0280b8067
  | 7, 0, 12 => 0x430148080e00140b00a70000140b00a01a0486180c70000200281616c0340907370000200291d0140780b8417000000040700040280f00c60000200b00a0c80c4060157000020028160143e40680c7000020028160141380a89170000200281603a0280b80c7000020430050140342b80c70002a4028160f20340b84e7000020028163720780b80c70000200281601451c0f00c70004305e8290100140b00a70000203c01608c11c0b80c70000140100a03c05c3400c7
  | 7, 0, 13 => 0x20218160140780b80c7000014150160140780900c7000020028160140780609170000a40400502c028068677000020028160140484280c7000020029bb0140780b80c70002fc040050020340b80c70000200b0020140346300c70000203800502c0280692e7000020380160141341880c70000140b00103c05c3400c70000200b17109605c1880c70000200281620a0340b80c7000020028420140343200c70000200b00a01a05c1880c70000200281601405cdd00c7
  | 7, 0, 14 => 0x20028d801a05ce080c70000203800502c0280680c70000140b05901a05c3400c70001c00180502c0280601570000dc0180502c0280680c70000200281638012c0b80c7000020028160140482680c7000014668160140345080c70000200b04501a05c1880c70000200280101a190060417000020028160146fcdf00c70000200281637a05c061687000020028163780340b80c70000140b00a01a3183400c70002a4028160140343204e70002f40400502c0280680c7
  | 7, 0, 15 => 0x200b02301a05c1880c700002002816014034e200c700002002816014034061c370000200b0210140780b80c70004f40281601405c3400c70000a40400502c0282689170000000180502c0040680c6000014668160020340b80c7000020028160147080b80c70000a40400509e0280681770000a40400502c0280686b7000020028520140780b80c7000020028880140340b80c70000200284f0140344e80c70000203800502c5c42580c70000200280103c6040b80c7
  | 7, 1, 0 => 0x20028160144280b80c70000200281e02e0b82b80c7000020028163926040b80c70000200281601405cad01570000140b00d0c80b83400c70000200b00a39005ce380c70000200b00a01a4841880c70000200280101a0783200c70000203800a01a15c1880c70000203800502c1140680c700000c028160140345680c70000200281601a5581700c70000200281600211c0b80c70000200280a01a05ce300c70000200281601a05ce280c70000200b00a14e0780b80c7
  | 7, 1, 1 => 0x149c8160140343400c70000a40400502c028068717000020028421940340b80c70000203800502c08c0680c7000020e58160140340b8447000020029ca0140340b80c70000200280a01a0482b80c70000200281601452c0b80c7000020028160145189d0157000020028020020340900c70000a40400502c028330177000020028160141984e80c70000200280a00205c2400c7000020028be0020340900c7000020028162680340609170000a40180502c0280680c7
  | 7, 1, 2 => 0x20028163a005ce780c7000390028160140340900c70000200b00a06219c0601570000205d8050020780b80c70100140100a00205c0601580000203801601a5701700c70000200281639c0340b80c70000200297f0140340b80c7000020028160140344009170000a4040050140342b8917000020bf00201a05c1700c70007340400502c0280b80c70000200280102e03020806700000c02816014034e600c70003b4040050020343200c70000200281601405c270157
  | 7, 1, 3 => 0x20028160021902680c70000200280103c05c0600670000a40400300a0580500d70000200280a01a05ce980c700002002816014034e900c70000200b00d0240b81880c7000020028500140780b80c7000020028160140780b80c70000140b00a01a4e83400c70002980403d02c0280680c7000020028160140340b9d170000a40400502c028068727000020028160140341c8917000020bf00a01a05c0d80c70003b40287b0140880b80c70000200280133e0780b80c7
  | 7, 1, 4 => 0x200501e02e15c1880c7000020eb0160140340b80c70000200281608a0780b80c700022c5480502c0280681770000201c01601a05c1700c7000020028d802e1342b80c70000200291d01405c2081570000580500d0c80c43400c7000020028160144380609170007540b0ca01a05c1880c70000a40400502c0280b88570000200282c01a05c1700c70000200b1d401429c0680c70000200b00a01a5581880c7000020028160140c00609170000200281637a0340b80c7
  | 7, 1, 5 => 0x1c0018160040280680c70002a40284f0140340b84e700001415016014048060157000020028160140300a891700002002816014048ec80c7000020380052c00280680c7000020028163b00340900c7000020698160420280680c7000020028160020880b80c70000140b00102e1a00601570000a40400502c0280b84d70100a80b00a02e0302201580000200298403c05c1700c700002058016014034320447000020028160142742680c70000200281601405ceb80c7
  | 7, 1, 6 => 0x2002816014778061dd70000200281601a05cee00c70000200281601476c0b81570000200280101a1902b80c70000207980502c0280b80c7000020028160140789080c7000020380050140782b80c70000200b00a01a05ca800c7000020028162680340b80c70000200282a0020780b80c7000020028160460780b80c70007680281601405c27015700002002888014034ab00c70007543800502c3280680c70000200281601432c3200c70000202181601405c060157
  | 7, 1, 7 => 0x2a4028160141980b84e70000a404005004004068177000020028163c60340b87370000200280a01a2742b80c7000020029e20140340b80c70000205a83802c0280b80c7000020028160022280900c70000200b02101405c060157000020029e10020340b80c7000020029c90020340b80c70000a40400517c004068177000780028160140340b80c70000209e0160140ac060917000000040050020780900c60000200285201405c0601570000200281601477c0b80c7
  | 7, 1, 8 => 0x200291d0140788f80c7000020c200a03c05c1880c7000020028160140880b85170004300400502c0040b80c70000200281705c15c0601570000201600a01a05c1880c70000200281601454ca900c7000020028162e26040b80c7000620040050020780b80c7000020bf0700040280680c700002002816014034061e47000020028160140340b88070000a4040050140340b8577000020028163a80280680c70000200b04601a05c0603970000200b00a14e05c060157
  | 7, 1, 9 => 0x20380050580280680c70000a40401601a05c170317000020028160144380b80c70000200281603c0481700c70002a402816014034270727000020028160140c00b80c70000200281601405c0615470000200b05908c0340b80c70000200b1e601a05cf280c7000020028160143e03200c70000200281601405c2890470006200281622805c1700c7000020028420143740b80c700002002816014034060927000020028d302c0280680c7000020028162c80341700c7
  | 7, 1, 10 => 0x2f41480800a0580682e7000020028160147b00b81570000140b00a03c1903400c7000020028160145600b8067000020380053080280f00c7000754028161940780b80c70000201c0880140340b80c70000200284201405c2680c70000580500d06219c3400c700002002816014134f580c700002002816014078ab00c70000203803802c0280680c70007a80400502c0280680c70000200281601a7a41700c70007a0028160140345680c7000020028163ce0340b80c7
  | 7, 1, 11 => 0x20029f102c0280680c70000200280102e0300a80670002a40281601405c2684e7000020028160145180a89170000201b80502c0282680c70007c0028160140340900c7000020028360140340609170000200280a02e1202b80c70000200281601405c0601570000200281608a4380b80c7000020028163de0280680c70000200281601a730f700c7000020028160145140609170000143d80a03c05c0604e7000020380020140040680c7000014f68160140340900c7
  | 7, 1, 12 => 0x200b0d801a05c1880c70100140100a1940780b80c80002ac028160140482680c7000020028160d20340b80c70000a40408600a0580500d70000200280103c05ca900c700002002816014048061f770003b40287b2200340b80c7000020028b90020340b80c7000020029f601405c2680c70000200b0de0140340b80c70007d40400502c0280680c70007d00400502c7cc0681770000200280102e1340604170001c0f900502c0280680c70000a40407000a0580682e7
  | 7, 1, 13 => 0x200281601a47c1700c7000020380020140340604170000200284002c0280680c7000020028160140340611170000a80b0020140340900c7000020028160141345680c70000202480502c0280680c70000209e0160140ac0b80c700002038016014078ae00c7000014668160140343200c7000020bf0020140780b80c7000020380050020780b80c7000020050170ae0c40601570000200281608a05c0601570000200b00a01a05cfc00c70000148e80a01a05c340417
  | 7, 1, 14 => 0x200281604605c060157000020028163f60340b80c70000200b00a03c0481880c700010c0b00a01a05c3400c7000298150160140340609170000200b05d01a05c1880c70000140b00a01a1a00609170000001480800a0040f01760000140b01709a0b83400c70000200280103c05c2680c70000140b00a02e1a00616870000200281601a05cfd00c70006200b00a22805c1880c70000200281601411c3200c7000020028160147e40b80c70000200b00a2c80341880c7
  | 7, 1, 15 => 0x2ac0280a01a0482b80c700002002816014034ab08070000200b0e30140340b84470000200282c0140780b80c7000020028160b20346300c70000200281601405cfe80c700a0a80b00a01a0480604180000140b00a04a05c3400c7000020028160020347100c70002a40280a01a05c2b84e700002002816014484060157000020028160147f00b80c70000203800501415c06015700000c02816014034ae00c70000201b8050140342b80c70000203800502c3600680c7
  | 7, 2, 0 => 0x20028880ba0340b80c70000200298401405c2400c70000200281601a05d0000c7000020029390040280f00c70000203800502c1740680c70002f40400502c028069ff70000581080a01a05c3400c7000620028880144500b80c70003b40400500205c2680c7000020028160dc05c1700c70006203800502c0288a00c7000020ff0160140340b80c70002f41480802c0280683170000201c0160140780b80c7000020380020140340f00c70000142900a01a05c3400c7
  | 7, 2, 1 => 0x200281616c0340b83970000140681705c15c3400c70000140500103c05c3400c7000000028160140340f80c60000a40400502c0780b82e70000200287401a12c0b80c700002002a050140340b80c70000200280101a05d0200c700002002a0301a05c2b80c7000020380050be0280680c7000020029af0020340b80c70000a40407002c028068317000058050a701a05c3400c70000200280a01a15c5680c70000a40420200a0580500d70000210080502c0280680c7
  | 7, 2, 2 => 0x200281601a05c7480c7000020028160141b87b80c70000210480502c0280680c70004301480502c0280b8687000020028160146790400c7000020028160140350380c7000020028160145180b81570000a40400502c028068127000020028360140340b80c70000200281601a060060917000020028160148180b80c70000200280a0e8034060917000020028160142a80b80c7000020028160145140b80c7000020028d801a0482b80c700059c040050020340b80c7
  | 7, 2, 3 => 0x7540281619405c060157000020028160145580601570000200283608a0340b80c7000020028560020340b80c70000210500502c0280b80c70000205801601405c268447000020029a30146882680c7000020028162200340b8517000020b080502c0280680c70000200281619411c0b80c70000580501709a0c43400c70000200287b014078060917000020028160240b80601570000200280103c3c00b80c7000020028161d40340b80c70000200b00a01a47c1880c7
  | 7, 2, 4 => 0x200b00a0dc05c1880c70000140b17109605c3400c70000200281601483c0b80c70000200280a01a05d0704170000140b00a01a05c3400c700000c028160140341580c70000200b03301a05c1880c70000200280a1f00780b80c7000020028160148340b80c7000020050a70e80340b80c7000020028161b00780b80c7000020380160040282680c7000020028160140883200c70000140b00a0c81a00601570000200281601405d0600c70000140520b01a05c3400c7
  | 7, 2, 5 => 0x2002816002034780917000020218160140343b00c7000020028160140e80680c70000f40280f02c0280680c7000020028160ba0780b80c700000c028160140340f80c70000200280102e1342b80c70000200280a1f015c0609170000a40421000a058050177000020028160145900f00c70000200280103c05c0c00c70002a40180502c0280680c70000200291d0020780b80c70001c0028160141343400c7000298150160140340b80c70000201c0160140340b8807
  | 7, 2, 6 => 0x2f41480800a0580501e7000020150020020340b80c7000020028162920340b80c7000020028160140350900c70000203800502c0283700c700000c028160140341700c70000203806d02c0280680c70000205800a01a05c2b84470000203800502c0cc0680c700002038016014570060157000028068170ae0c43400c70000140b04501a05c3400c7000020028160140482400c7000020028160148440b80c7000020bf00201405c0601570000a4040160140780b8317
  | 7, 2, 7 => 0x140b00a01a4843400c70000200280101a05d0a80c70001c00280a01a15c3400c70000200b00101a0c40609170000200280a19605c2b80c70000a40407000a0580501e70100140b0020140480601580000200b00a01a5705680c70000140b02301a05c3400c70000200281602e1e81700c70000203800502c0283780c70000200b00a0240c40601570000200281604e0280b80c70000200281642805d0980c7000020380020140342b80c70003b40287b01a05c1700c7
  | 7, 2, 8 => 0x201c01601405c060157000020028160140340600770100141500101a05c060418000020db00502c4540680c70000200281601a0b80603270000200281612a0340b80c70101c00282a02c028060158000020028420140340900c70000200281601a05c0c00c70000200282c01405c0601570000140b00a01a05d0b00c70000201e80502c0282680c70000a40400502c0040686470000200280a0e80340b80c70000140b00a19405c2701570004300400502c0283200c7
  | 7, 2, 9 => 0x200280a0020880b80c70000a40400502c05c170157000620028160144500b88070000209e02c0140ac0b80c70000208681608c0340b80c7000020028160140788f80c70000200280101a0480604170000202f01601a05c1700c7000020028160140350c00c70002a4028160140340904e70000200287b0140780b80c70000a40400502c0280689d7000020028160140350b80c7000020028162440280680c70000a4040051b00340b85770000200281601a2841700c7
  | 7, 2, 10 => 0x209e0050020780b80c70000200280a1f005c2b80c7000020028f201405c0601570003b43d80a01a05c1880c70000200280101a0780900c7000020028160660780b80c7000020029170020780b80c70000200b00a01a0c50d00c70000201e8050140342b80c70000200280a0460780b80c700002002816014034780327000000040050020340b85160000148e8650140340b84170004300400503a0280b80c7000020028164320280680c7000020028160ba0340b8807
  | 7, 2, 11 => 0x878040050020340b80c70000200280103c05c0604470000140b00a01a5583400c70000200280a03c05d0e80c70000000180502c0282680c6000020028650140780b80c70000140b0650140340609170000146681601405c2680c70000200b00a02e1e81880c70000a40400502c870050177000020028160020347b80c7000020028162520280680c700000c02816014034cf00c700002002a1b01a05c2b80c70000203c07002c1180680c70000140b00d0240b83400c7
  | 7, 2, 12 => 0x200281609605d1100c7000000040050a412c0b80c6000020028020140780609170003b4040050020340900c70000200294e0140340b80c70003b4380050f60280680c70000200b00a01a2841880c70000a40400502c0280b84870004f40400502c0280b84e70000140501e02e15c3400c70000200b00a01a0c406032700002002a210140780b80c7000020028160148800b80c70000205a80502c0040b80c7000020028161b005c0601570000200281601487c0b80c7
  | 7, 2, 13 => 0x200281644e12c0b80c700059c028160144500b80c70000a40401601405c1881570000200281601a05d1300c700002002816014034d080c70000211280502c0280680c7000020028160ba05c0601570000200280a01a05d1200c70000200b00101a05c1880c7000020028160140351180c7000058328210140340b80c70000203800502c0283d00c7000020028162200343200c7000020380020020340b80c70000200281601a05c17051700002002816014590060157
  | 7, 2, 14 => 0x20028160020482680c70002f41480800a0580501570000203800502c1f80680c70000a4040050840280681770000209e0160145901580c7000000018050140342b80c60000b43800300a0580500c7000020028160148a80b80c70008a4028160140340b80c70000146680a01a05c2b80c70002f40400502c0040680c70000200281611405c1700c7000020028164500340b80c70001c00b00a01a5703400c7000020028160020780609170005f80100a01a05c3400c7
  | 7, 2, 15 => 0x203c01608c0780b80c70000a4040050020340b8417000020580160140340904470000200281601405cb500c7000020028160b20340609170000a40407000a0580501570000a40403700a0580500d70002a4028160140344e84e7000020028520020780b80c70000580500d0240c43400c7000020028880020340b80c70002380180502c0280680c70000200280a08e05c2b80c70000203800502c0040680c70000203805e02c0280680c7000020028160145a40b80c7
  | 7, 3, 0 => 0x200b00a01a05c1885170000140b0650140340b80c70000200281601447c0601570008bc0400502c0280680c70000140b00a1fa0340b80c70000a40400502c028068ad70000200281601432c0900c7000014c200a03c05c3400c700002002a2e01405c0600670000e00b00a01a05c3400c70004f40400502c028060917000021168160140340b80c70000140b00a01a05d1600c70000a45580502c028068127000020028164560280680c70000141600a01a05c3400c7
  | 7, 3, 1 => 0x200b00a11405c1880c7000014150160140343580c7000020028160140351980c70000200280101a05c0623270000200281600205c2701570000200281601405c1901570000200281646205c0601570000140b07501a05c1700c70000dc150160140340b80c70000a40281601a05c1706870000200b05914e0340b80c70000200280101a0482b80c70000a4040050020340f01770008c00b00a01a0481880c70003b40287b0140780b80c7000020028161fe0340b80c7
  | 7, 3, 2 => 0x20028160148e00680c70000a47680800a0040681770000000404902c0280680c600000c0281601467c0680c70008dc1480800a0580500d70000200280a0c81342b80c7000020028160140785080c70000203800502c0280685170000200281606605c06015700002002816014078060327000020028162060340b80c700002002a3602c0280b80c70000200280a01a05d1a80c7000020028160148d00b80c7000020028020140780b80c70000200291d0140783200c7
  | 7, 3, 3 => 0x140b00a2c80343400c7000020028160140346300c70000209e0160660ac0b80c70000200280a04405c2b80c7000020028160143e00900c7000014050170ae1a00601570000203800502c0284500c70000140b0d801a05c3400c70000140b00a0ea0347b80c70000140b0650460340b80c70000200284f0a80340b80c7000020028160020780b80c70008e80b00a01a05cc900c70000140b0ca01a05c060c970000202f0160140780b80c7000020028164720340b80c7
  | 7, 3, 4 => 0x201e8160140341580c7000020028160140340ba3e70000580507501a05c1880c70004f40400502c0280b80c7000020028160020300a89170000211e8160140340b80c70000a40b00a01a05c188687000020ba0160140340b80c70003700400502c0280b80c70000140b00a03c0483400c70000140b05d01a05c3400c70000a40400502c0040b84d7000020028160b20340b80c7000020028160140340623c70000200280103c05c2400c7000020028160148ec0b80c7
  | 7, 3, 5 => 0x200b00d02e2501880c70006300180502c0280680c70008c00b00a01a05d2180c70540580500d02e03027044800000c0282a02c0280680c7000020028164840340b80c70002f41480502c0280686870000a40407002c0080500d70000200281601a1901700c7000020028160149040b80c70000200280a1140482b80c7000020380164800280680c7000020028882b20340b80c700001415016014034060727000020028160140351f89170000a404005346028069a27
  | 7, 3, 6 => 0xa4040050020340b85770004300400501405c2b80c70000200280a48a05c2b80c70000200b03401a05c1880c7000020029a31720280680c70000140b0650140348480c70001c0028160141d40680c70000000400500205c0600660000203c01608c05c060157000014668160140340900c7000020028160140780b85170000a43800502c0280686870000200281648812c0b80c70000a40400502c02865817700000c0281601a05c1700c7000020028160146180680c7
  | 7, 3, 7 => 0x200b00a05605d2700c70000200b07901a05c1880c70000200281618a0340b80c700002002a4d0140780b80c7000020028160149300680c70000203800502c0344a00c70006200180502c0280680c70000200281601405d2580c700002002a4a02c0280680c700002002a490140780b80c70000200b2480140340b80c70000200281648e0340b80c70000200281601411c0900c70000200281648c05c2680c70000200293902c0280680c7000020028160020340b8807
  | 7, 3, 8 => 0x20028d81f005c2b80c70000200281602e0b8060067000020028160024380b80c7000020028160020c00b80c7000021288160140340b80c70009403800502c0280680c700002002a4f0140340b80c70000202e00502c0341700c70000203800502c0d00680c70000205a80502c0283200c7000754040050020780b80c7000020028160144385080c70003b40287b01405c0601570000211283802c0280680c70000140b00a01a47c3400c70000140b0650140340b8417
  | 7, 3, 9 => 0x200280a2100340b80c70004c80400502c0280681770000140b00a0dc05c3400c70000201680502c0280b80c70000200281601494c0b80c70000200100101a05c0604470000140b03301a05c3400c70000200b00a01a1901880c7000020028160142840601570000a40400502c0287c0177000020028160149480b80c7000020028160143882680c70000200281622005c2680c70000203800502c1e40680c7000020028160140301901570000a40403d00a0580500d7
  | 7, 3, 10 => 0x20028880140343200c70000205a85c00a0580500c7000020028160149580b80c7000020028164aa05c0601570000140b00a0ea0780b80c70000203800502c0284d80c7000020150420140340b80c70000a4028160140780b86870000200280103c05c1880c70100a80b00201405c0601580004f40400502c028a301770000200294a0140780b80c70000200281600205c060157000020028160140352a00c70000202f01601405c06015700000c0b00a01a05c1880c7
  | 7, 3, 11 => 0x202e0160140341880c70000200b03b01a05c1880c70100a80b00a01a0302209180000200b00a3c60340b84470000200280a01a3882b80c7000020028160140880900c70000140b00a0241a0060157000020028160020340611170000200281603c05c4a00c70000200291001a05c2b80c700002002a570020340b80c70000200291d0140342089170001c00180502c0280680c70000201b82a02c0280680c70000209e0160020ac0b80c70000200281601a0b83380c7
  | 7, 3, 12 => 0x200b00a02e0c40600670000200281609a0b80609170000200280a01a05d2d00c70000a40400502c0292c80d700002002816014030489687000020028160680780b80c70000200284f01a05c1700c700002002a580140340b80c70000001480300a0580500d60000200280a0e81b80b80c70000200281601a1ac1700c70000a4028cd02c02806817700000c028160140342680c70000200280103c05c3400c7000020028160146000b80c70000140b00101a1a0060917
  | 7, 3, 13 => 0x20028160141902701570000203800502c0ec0680c7000020028160149740b80c70000200281601405c2881570000200288801467c0b80c70000200285201a12c0b80c700002002816014094060917000020028160f20780b80c7000020028012280780b80c70000208e8210140340b841700059c028160146080b80c70000200280a03c05d2e00c70000a40400502c028238177000020218160140340609170003b40280a01a05ca080c70000200281601405d2d80c7
  | 7, 3, 14 => 0x20028160143c02689170000200280103c12c0b80c7000020028160143d00b80c700002002a610020340b80c70000200b00a14e034060917000020028360140345080c7000020028160140353000c70000212f8160140340b80c7000020028160cc05c1700c70000200b0210140340609170000203800502c0280600670009781480800a0040681770000200b0a701a12c0b80c7000020028160143c0428917000020028520140340609170001e00b04601a05c3400c7
  | 7, 3, 15 => 0xc028160140780b80c70000140b00a02e1e83400c7000020bf1390040280680c7000020028160025180b81570000200280e01a05c0604470000203805602c0280680c70000a40400502c0040681270000200280d05c15c060917000020028360020340b80c70004300400502c0280900c70000200280a002078060917000020028160140783200c7000021310050020340b80c70000200b00a01a0c43380c7000020028160025140b80c70000200281601a1c41700c7
  | 7, 4, 0 => 0xa40400502c0283204d70000200180502c0341700c70000200b00a09a0c40609170000140b00a01a1a0060327000020028163720340b80c70000202780a01a05c1880c7000020381ed02c0280680c70000200281601451c0680c70000200b00a01a1ac1880c70000200281601a0b80607270000200281639212c0b80c70000200281622e0340b91670004301480800a05805091700000c028160140347800c70000a40426300a0580500d70000200b002014034060327
  | 7, 4, 1 => 0x200281601405c0616870000200281601405d3401570000202d8160140780b80c7000298150160020340b80c700002002a670020340b80c70000200280a01a3c02b8917000020028160149982680c70000140b00101a05c3400c70001780b00a01a05c3400c70000200281602e2141700c7000020f080a03c05c1880c700002002a6501405c3d00c70000200b00a4c80340b80c7000020028160146380b80c70000200291d0140340b84170000140b00a01a2843400c7
  | 7, 4, 2 => 0x200281616c0347b87370000200281601405d3480c70000200284201411c0b80c70000200b00a0cc05c1880c7000020218160140340b80c70000140b00a0ea05c060157000020028162e212c0609170000202e00502c0280f00c7000014150160140340900c70000203800509e0280680c70000200281602e1341700c7000020028160760780b80c70000a40400502c028110177000020028162680343200c700000c0291d02c0280680c70000a40281601405c340157
  | 7, 4, 3 => 0x140b0650140348f80c7000020029710a412c0b80c70000200500d0ae0c40609170000200281608a034060917000020028520140340b80c70000200281602e2500601570004780400502c0040680c7000020028be01a05c0c00c70000200b00a01a1c41880c700002002a650020340b80c700002002a6b0140780b80c7000020028160140940b80c70000140b04f0140340b84e7000020028160149a80680c7000768028160140340b84e70000200280103c05c9200c7
  | 7, 4, 4 => 0x200b00a01a0c40607270000a40400502c028450127000020028160143dc2680c70000200281606805c0601570000200b00a14e0340b80c70000203c0162521180680c70000203800502c0283300c700022c0400502c0280b8157000020028160141880b80c70000213600502c0280680c70000200b0210140340b80c70000200291d0460340b84170000200280201a05c0c00c700002002816014034320807000020028160140780b86170000a404005014034320577
  | 7, 4, 5 => 0x20028160140c03200c7000020028162440040680c70007a03800502c0280680c70000140b00a01a05c3405170009b8028160140340900c7000020028160140783380c7000020028160f205c060157000020028160140340ba6d70000200280d02e0b82b80c7000020018160140341880c7000020028160460340609170000200280a0020780b80c7000020028740020340b80c7000020028162200340900c70000140b00101a4843400c70000200b0b601a05c188737
  | 7, 4, 6 => 0x140b00a11405c3400c70000200b0210460340b80c70000200281624a0349200c70000200b00a0d405c1880c7000020028160140340b92e70000200b00a02e1341880c7000020b981608c0340b80c70000203800502c2d80687370000200281601467c0b88070004301480800a0580501770000200285901c0340b80c7000020028160144383200c70003b40287b0140343b00c70000200287b0020780b80c70000200b00a02e2141880c70000200280101a05c0d80c7
  | 7, 4, 7 => 0xc0281601405c060157000020028160146b80b80c70000140b12701a05c3400c70000213780502c0280680c7000020380051720280f00c70000200281624c0340609170000200281601c0340b80c70000203800502c0284280c70002f40400502c0282680c70001e0150160140340900c7000020028160141900601570000200280a01a3dc2b80c70000200280a4160340b80c70000200280a22e0340b84170000200284f0140780b80c7000020028160140783580c7
  | 7, 4, 8 => 0x200281601405c0612c70000209e0160140ac3200c70000205f00101a05c1880c7000020028164e60340b80c70004f00180502c0280680c70000200288801405c2680c70000200280101a05c060067000020028160020343b00c7000020028162520040680c70000203800502c0282680c7000020028162e212c0b80c7000020028011f005c2b80c70000205a80501405c2b80c70000213900502c0280680c70000213881601405d3800c7000014940160140340b80c7
  | 7, 4, 9 => 0x200280a03c15c0609170000000400503c05c0c00c6000020580050020780b80c7000020028160140783880c70000200281601403406009700075402816194034060917000020028160140353a00c70002c0668160140340b8447000020028160141380a87270000204300502c0341700c70000200500d02e15c1880c70000200281608a0340b80c700002002a210020780b80c70000200100101a05c1880c700000c028160140340604470000200281600287c0b80c7
  | 7, 4, 10 => 0x2002816014078060727000020028160020349500c7000020380050140342b80c7000020380050040040680c70000200b00a01a9dc1880c70000201501601411c0b80c7000020028164ec0340b80c7000020028160460340b80c70000200280a0241342b80c7000020028160149d40b80c70000203800517c0040680c70000202e00502c0280601570000200281600267ccf00c70002f4040050140342b80c70000200281607605c0601570000200291d0140780900c7
  | 7, 4, 11 => 0x140b03401a05c3400c7000020bf0020140940b80c7000020028160140343b0517000020028164f60340b80c7000020bf0020140340609170000a40400502c028068e270000140b00d02e2503400c70000200281601a05d3d00c70000200180502c0280f00c70000a40400502c4400681770000200280a0020c00b80c7000020028361f40340b80c70000140080d02e1a13c80c70000200281616c0780b8737000020028160140349080c70000213c0160140340b80c7
  | 7, 4, 12 => 0x200281601419c0601570000a40400502c2780681770000140b07901a05c3400c70000200281624c0340b80c7000020028160149fc0b80c70000203801601a0b81880c700002002816014518320157000020028360140343200c7000020028160147482680c70000200281601405d3f00c7000020028160149f40b80c7000020028b60020780b80c7000020f080a01a05c7400c70003b4040050020880b80c7000020028160145143200c70000140b00a4f805c3400c7
  | 7, 4, 13 => 0x3940180502c0280680c7000020029840140780609170000140b0650020340b80c70000140b0011fa0340b80c7000020b98020140340b80c70000200280a02e15c2701570000201c0160140340609170000200280a01a15d4200c7000020028165060340b80c7000020028165040340b8737000a04028161940340b80c70000200282c014034060917000014050750e80340b80c7000021400160140340b80c70000200281637a05c2680c7000020430160140341880c7
  | 7, 4, 14 => 0x140b00a01a1903400c70000140b07b0140340b85170000a40400502c034170917000020028165100340b80c7000754028161940340b80c70000000400103c05c1880c6000020028be0020780b80c700000c0b0020140340b80c70000200284f01405c060157000020028160141ac0601570000140b00a01aa1c3400c7000020029600140340b80c70000140b00a01a05d4304e70000140b00a02e1a14280c70000200280103c6080b80c70000200281601a0481700c7
  | 7, 4, 15 => 0x200281601a05d4680c70000000407000a0040f00c600000c028160142340680c7000020028160140354609170000a40400523a0280f01770000200280103c05c0609170000200b00a01a05d4580c7000014e58160140340b84e7000020028160140354500c70000200281626805c2680c70000200280a0680780b80c700002002816014a240b80c70000200280a03c05c2b80c7000020028020020780b80c7000298150160140343200c70000dc0282a02c0280680c7
  | 7, 5, 0 => 0x200280a0ae0300a89170000200b01e02e0b81880c7000020028161b0034060917000020028160020346300c70000200280a1620780b80c70000202e0160040280680c70000200b00a01a05d4880c7000020028160141c40601570000205a80502c0280900c70000205800502c0280683270000200281601405c268807000020bf0020140340b80c700002002a900140780b80c70000a40400501405c2685770000200281601a05d4780c7000a38028161940340b80c7
  | 7, 5, 1 => 0x20028160140300a872700062002816014450060917000020028160140784100c7000020028210140780b80c70000200281601a1900c00c70000200b00a01a0481880c70000200293401a05c2b80c70002982e02a02c0280680c70000200280a0e80343200c70000200b00a01a0c4062957000170028160140343400c70000140b03b01a05c3400c700002002a9402c0280680c700002002816014a4c0b8157000020028165240340b80c70000200280103c05cd100c7
  | 7, 5, 2 => 0x205a8160140ac0b80c70000a40401601403418891700a0a80b00a02e0302701580000200287b0140783200c70000200180502c0280601570000a4d200800a0580501770000200282c0140340b80c70000200280a3be05c2b80c7000020028160ba034060917000020028162620340b80c7000a5c3800502c0280680c70000200b04601a05d4b00c70004f40400502c0040b80c70000140b00a02e1a0060067000000028650140780b80c60000200281616c05c398157
  | 7, 5, 3 => 0x200280103c05c0604e70100140b00101a05c0613680000200281601a2741700c7000020028160147080900c70000209e0051100280b80c7000020028160140354c80c7000020028880140340900c70000200280a01a05c2b88070000200280a01a05c9680c70000205a80504e0280b80c7000020029840140780b80c70000204300502c0280f00c70000200281601405c0a96870000200281601a05d4c00c70000201c0160140340b80c70000203800502c0781700c7
  | 7, 5, 4 => 0x2002816014134061117000020028160140340ba9d7000020028f20140340b80c700002002816014a700b81570000200280a21c05c2b80c70000200280a06005c2b80c70000200281601405d4d80c70000000400500205c2400c60000200280a1f01902b80c70000200291d0140348f84170000140b00a01a19c3400c7000020028be0020c00b80c70000200293902c0040680c70000200b00a01a0c54d00c70007c8028160140340b80c70000a40400502c0340b82e7
  | 7, 5, 5 => 0x200280a02e15c0601570000143d80a01a05c2704170000200280200205c060157000020028161b00340b80c700002002816014048270157000020028160142300b80c70000140b00a09a1a00609170000a40400502c028068f77000020028be00205c0601570000200281601405d4f00c7000020028160020349d00c70000142780a01a05c3400c7000020029250020780b80c70007540180502c0280680c70000140b00a01a1ac3400c7000020028162e205c6a80c7
  | 7, 5, 6 => 0x20028160ba0340b80c70000206c00d02e15c1880c7000a900b00a01a05c3400c7000020028160660340609170000200b0210140348f80c70000200281602e1201700c7000620028160144500b80c7000020028160145900680c70000a40400502c074050177000a8c0281601405d5100c70000200281601405d5080c70000200b00101a1901880c70000a4040b500a05805017700002002aa00140340b80c70000200281653e0340b80c7000020380160140781880c7
  | 7, 5, 7 => 0x140b00a01a1c43400c700002002816014034f480c70000200281601405d5400c70000200280a01a15c061117000020028240140340b80c70000200285f0140340b80c700000c028160140341880c70000200280a54e0340b80c70000a4040160140340b83170000200281601405d5300c700002002aa50140780b80c70000209e00a05605c2b80c7000020028160140780900c70000200b00a01a2741880c70000140b00a0cc05c3400c7000020028160141b8060917
  | 7, 5, 8 => 0x200280d02e0600604170000200284201a05c1700c70000a40400502c0280904d70000200283601405c2680c7000020380051b00342b80c70001780b00a01a05c0604e7010014150160140300a89180000215580502c0280680c70001c00180502c0040680c70000203c0165540340b80c70002f41480800a0580500d70000140500d0ae1a0060917000021548160140340b80c70000a40400502c0280f09170000200b01705c0c40601570000200280a20405c060157
  | 7, 5, 9 => 0x2002aaf0140780b80c70000203c0050e80340b80c70000200281655c0340b80c7000020028460020780b80c70000140b0b601a05c3407370000a4040051100280681770000140b00a01a1a00607270000200281601405c062ad70000a40407000a0580500d70000200b00a14e1b80b80c7000020028165580340b80c70000201c016014034ab00c70000200280a01c0340b80c70000140b13e0140340b84e70000201e816014034060447000020018160040280680c7
  | 7, 5, 10 => 0xc028160140348a00c70000200281601405d5880c70000200281622e0340b87370000200280d03c05c0c00c70002ac0281601a0481700c70000140b00a02e2143400c7000020028162680340900c700002002816014ac00b80c70000140b0650140343200c70000204300502c028060157000020028160140345700c70002a40281601a05c1704e70000203800502c0b80601570000201b80502c0341700c700042c0400502c0280680c700000c028160140343400c7
  | 7, 5, 11 => 0x200281601405d5900c7000020b98050020780b80c70000209e00502c0280b88070000200280a28c05c2b81570000203c01608c034060917000020028160140340908070000a404005014034090577000020028164620340b80c70000200b00a2860340b80c7000020028020140783200c70002981501601405c2680c70000200280a28a05c2b80c70000200281601a0b85680c70000140b00a02e1343400c70000200b00a02e1201880c70000200281601425c0b80c7
  | 7, 5, 12 => 0x200293e0140780b80c70004780400502c0282680c7000020028160141b80b80c7000020028163387302680c70000203800502c0282400c7000020028160142680b80c7000020028160020783200c7000020028160660340b80c70003340b00a01a05c060447000ad4042b402c02806817700000c028160140342580c70003b40400501a05c0c00c7000020028b60e80340b87370000200b00101a0c43380c7000020028ec0140340b80c70000215980502c0280680c7
  | 7, 5, 13 => 0x2002816014034062ba7000020028160141e8060917000020028160140784e80c7000020028160140c00900c70000200281601aae55c00c7000020028160460348f80c7000020028160141bc0b80c70000200280a1f005d0200c70003b42187b0140340b80c70000145f00101a05c3400c7000020028d803c05c2b80c70003b40287b0140340609170000200280a01a05d5b80c70000200280a01aad82b80c70000202100a01a05c1880c7000020380160140347000c7
  | 7, 5, 14 => 0x140b00a2421343400c70000200281601405d5e00c7000020028160ba034ab00c7000020028160b20343200c70002981500a01a05c2b80c70002a40b00a01a05c1884e7000020380160140c40601570000140500d02e15c3400c7000020028360143ac0b80c70000201b8160140341880c70000200281600251c0680c7000020028160144380900c700062002816014450ab00c70000a40400502c0280f01770000140100101a05c3400c7000020028165760340b80c7
  | 7, 5, 15 => 0x400150160140340b80c7000020bf0050020780b80c700002002816014048060157000020028020140940b80c70000140b00a01a05d5e80c70004f40400502c0283200c7000020029400140340b80c7000020380050840280680c70002ac0b00a01a0481880c700027c0180502c0280680c70000200291d0020340b8417000000040700040040680c60000200281602e1340c00c70100141501601405c0601580000200080d02e0c40604170000200280a0e805c2680c7
  | 7, 6, 0 => 0x2038005002034060417000020218160020340b80c70000200280a01a8482b80c70002a43800502c0280684e70000203806d0140342b80c7000014150160020340900c700002002816002034060917000478040050140342b80c70005e80400523a0280681770000200299c01a7302b80c70000202f0160140340609170000200281601a05d5f00c7000020028e30140780b80c7000020029bb0020340b80c70000200281600205c0616870000200b00a01a0c45680c7
  | 7, 6, 1 => 0x20028165840280b80c70000140500d24215c3400c7000020028520020340b80c70000a40400502c4d00681770000209e0160140ac0900c7000020028165820340b80c70000205801601a05c170447000020029a301a6881700c7000020028160142880b80c7000020028160140356000c7000020028160020940b80c70000200280d02e0604a00c70000200281657e0340b80c70000580681705c0c43400c70000a40400502c0280a89170000200080d03c05c1880c7
  | 7, 6, 2 => 0x3b40400101a05c1880c7000020380160140340d80c70000200281619605c1700c7000020380050020340f00c7000021628160140340b80c70000200b0a70020340b80c7000020028160141d82680c7000020028162520282680c7000020380160140347400c70000200b0210020340b80c70000203c01608c0340b80c7000021620160140340b80c700002002ac30140340b80c70000200280d02e0602b80c7000020518160140340b80c7000020380160040341700c7
  | 7, 6, 3 => 0x20028420140780b80c70000000400502c02819015600002002816014b240b80c70004301480800a0580081770000216400502c0280680c70000001b82a02c0280680c60003b40287b0140340b80c70000000400503a0280b80c60000201c0160ba0340b80c70000200280128c0780b80c700062002816014b1c0b80c70006201c0160144500b80c700002002ac602c0280680c7000218028160140343400c70000143280a01a05c0604170001c00281601a0b83400c7
  | 7, 6, 4 => 0x200281601a05d6680c70000201b80502c0280f00c7000020028160140340603270000a40400502c0281801770000000280103c05c3400c60000143280a01a0780b80c70000209e01601405d6600c70000200b00102e1341880c7000020218160140340b85170000140b2cb01a05c3400c70003b40407000a0040680c70000200281601414c0b80c70000200281601403428891700000c028160f60280680c70001c0028160140356500c70000200281601405c3d00c7
  | 7, 6, 5 => 0x14150160142280900c7000020d180a01a6881880c70000b40180502c0280b80c70000200280103c05c06041700002002816002190060157000020028160142a80900c70000203800502c028068ef7000020028160145140900c70000200280a01a1d82b80c7000021670160140340b80c7000020029290140342b80c70002a4028160140780b84e70000a40400502c028870177000020028160144a82680c7000020029170020340b84170000140b07901a05c0604e7
  | 7, 6, 6 => 0x20028160020340b80c70000202f0160140340b80c700002002ad20020340b80c7000020028161f005c1700c7000020028650140340b84170000200281601451809015700002002ad10140340b80c7000020028160fc0340b80c70002ac028160140780900c7000020028165a00340b80c70000200281659e0340b80c7000020028360140340900c7000020028162200880b80c70000201e80502c0341700c70000a4f500800a0580500d70000200280a02e1203d00c7
  | 7, 6, 7 => 0x140b01e02e0b83400c7000020380b002c02806844700002002ad40140780b80c70000200280a33e6782b80c7000020028164aa0340b80c700002002816014b4c0b80c7000000040210140780b80c60001c00b00a01a0c43400c70000200b00a19605c1880c70000200281608a0345080c7000020028160140785680c70000a40400502c0280b8157000020028160142740601570000a40400502c7bc0500d70000203800502c0042680c7000020028d802e15c060157
  | 7, 6, 8 => 0x620028160ba4500b80c70000200b0af0140340b80c7000298150160140340900c700002002816014034062da70000216c8160140340b80c700000c5800502c0280680c70000140b00a01a0483400c70000a40413c02c0281581770000200280a01a4a82b80c70000216c00502c0280683270000140b0ca01a05d6b80c7000020028880144500b80c70000216b0160140ac0b80c70000200280101a05c2400c70000200080d02e15c1880c7000b54150160140340b80c7
  | 7, 6, 9 => 0x180502c0341700c60000146681601a05c1700c70000140b00a0ea034060917000020028160020349080c70000200281601a05d6e80c7000020380050020342b80c70003b4040050020780b80c70000a402816014034340917000020028160140340badc70000140b07501a12c0b80c70000200282c0660340b80c70000216d8160140340b80c70000200291d01405c0600670000203800502c0286580c70000a40400502c0280691170000140b06501405c2680c7
  | 7, 6, 10 => 0xb840400502c0280681770008c0028160140340900c70000200281601a2500609170000200b00a1f005c1880c70000200281610e0280680c7000020028165c00340b80c70000200281608e05c1700c7000020028160140340b85170000201e8160140341880c700059c0287b0140780b80c70100140b00a02e1382201580000200b00a01a05d6f80c700002002ade0020340b80c7010014010011620340b80c80000200280103c2e80b80c70000200288801412c0b80c7
  | 7, 6, 11 => 0xa40400502c028a281770000203800502c0287c00c70000580501e02e0c43400c70004300400502c2780b80c70000200281601a0480c00c70000580507514e0340b80c70000143280a01a05c2b80c700000c0281616c0280680c700002002816014b940680c70000200280a0e80340900c7000020028160680340609170000217201601a05c1700c700002002ae30140780b80c70000205d8160142e80b80c700002002ae20140340b80c70001c0028160140340f80c7
  | 7, 6, 12 => 0x200281601a05caa80c70000200281601405d7400c70000200281601a05d7380c7000020028160b205c2680c7000020380160040280f00c70000217300502c0280680c70000a40400506c0280681770004f40400502c0280b9687000020b98020020340b80c70000200287b0140780900c70000200284201405c0601570000200281624e0340b80c7000020028160f2034060917000020580160140780b8447000020029a3014078d100c7000020028160143182680c7
  | 7, 6, 13 => 0x2ac02816014048060157000000040050460780b80c6000000018160140341880c600000c028be02c0280680c70003340b00a01a05c1880c7000020028162b20340b80c70000140b00101a1903400c70000200280102e0302081570001c0028160140783400c700002002816002034ab00c70002a40281601405c2701570000201b80502c028060157000020028160140341904170000a40400502c0297481770000200291d014034320417000000040050020880b80c6
  | 7, 6, 14 => 0x200280a03c05cc480c70000201b8b002c0280680c70000140b00a01a2743400c70000200280a1f00482b80c7000020028160140340b8c070002fc028160140340b84e70000200b00a08e05c1880c7000020218160140343200c70002ac040050020780b80c70000146c00d02e15c3400c7000020028160c81341700c700000c028160040280680c70000200281601405c270067000020028160141900616870000200280103c05c2b80c70105cc0280101a05c060418
  | 7, 6, 15 => 0x1c0028cd02c0280680c70000200280103c05c060157010014010ca0020340b80c80000140b00a01a4857600c70000200281601405d7580c7000020028165d40280b80c70000140b00a0ea0340b80c70000200287401a05c0607370000142780a01a05c0604e7000020029a3268034d100c70000a45302a02c028068177000020028160140943200c70000200280a01a3182b80c70000a4028160140340b868700000c02816014034060917000020028160142b4060157
  | 7, 7, 0 => 0x200b00a14e0343200c70004f40400501405c2b80c70000203800502c0282380c70000200281601a05c4a00c70000200b0210140343200c7000020028011620780b80c70000200280101a05d3c80c70000200281601a05d7680c70000200293902c0282680c70000200281601405c6100c700002038016002034ae00c7000020bf0020020340b80c70000200281604405c1700c7000020028520140343200c70000140b01705c1a00601570000200285901a05c2b80c7
  | 7, 7, 1 => 0x3b40400500205c06015700002002816076034060917000020028160149f00b80c7000020028160680340b80c70000200280d0c80b82b80c7000020028160144500b88070000200280a0020783200c70000200b00101a0481880c70000200281601a05d7780c70000200291d01405c2080670000140b00a01a05d7700c700000c02816014034d100c70004781480800a0580500d70000201e80502c0280f00c70000a40400502c670069cc70100140b00a03c05c060398
  | 7, 7, 2 => 0x200284f0140340b84e70000201c0160020340b80c7000020028160140300309170000a4040050141d0068177000020028160f20340b80c7000020028160760940b80c70004301480800a0580506470000a402816014034908687000020028161140481700c70000140b00a01abc83400c70000200282c0020340b80c70000200280a03c05d7880c700002002af00140340b80c7000020028160144e82680c7000940028160140340b80c70000201680300a0580500c7
  | 7, 7, 3 => 0x20580160144380b84470000200280a0e83f80b80c7000020029390140342b80c70000200281601412c0b88070000206404302c0280680c70000140b00a01a05d7980c7000020029390040040680c70000140b00a02e1203400c70000200b00a0c81341880c7000020028160140786380c70000203810002c0280680c7000020029840020780b80c70000200280103c05c061167000020028161f40340b80c7000020028160140346c80c70000a40400502c0340b8187
  | 7, 7, 4 => 0x205801601405c220157000014668160140780b80c7000020029a3014688060157000020028162e212c3200c7000020028160141980b84e70000200281601426c0b80c70000200b00a04405c1880c7000058050170621a006015700000c028160140340604e70004300400502c05c1700c70000200282c0140ac0b80c700002002816014034062f57000020028160140354380c70000200281601405d4280c70000a4040050f60280f01770000200281601405d7a00c7
  | 7, 7, 5 => 0x200500d0c815c1880c70000200281608a0343200c70000a4040050143e00b85770000140b0650140340900c70001c00180502c0282680c70000203c01601a05d7c00c7000020380160040280601570000201b8160040280680c700000c028160140340b80c70000142100a01a05c3400c7000bdc028160140340b80c70004301480800a0740501770000200280a01a05d7b00c70000200280a01a4e82b80c70000000180502c0280f00c60000202180a0020340b80c7
  | 7, 7, 6 => 0x217d01601a05d7c80c70100dc02816014034060418000020028020140780900c700000c028160140340600970000200b00a1140481880c70000200b0020140345680c70000200280102e15c0601570000200284f0140340609170000140080d02e1a00604170000203800502c0281100c70001c0028160141a00601570000a40400502c028068767000020028ca0020780b80c70000dc028160140343400c70000a40400502c4a40500d70000dc150160140340900c7
  | 7, 7, 7 => 0x140080d03c05c3400c70000a40400502c028cf99e7000020028160020780900c7000020028160140341901570000202e00502c0280680c7000020028164426040b80c7000020028160760340b80c7000620028160024500b80c70000140b00a01a2b43400c70000200281601405c060cf7000020028160025900680c70000216a0020140340b80c7000020028160460343200c70000202d8160140340b80c70000200281d0140340b80c7000020028160145600b8157
  | 7, 7, 8 => 0x200b00a09a0c43380c70002f41480800a0580080d70000201e80502c0280601570004305e80800a0580500c7000020028160140340b86170000a40400502c0280692a70000206400502c0280680c70000201080a01a05c060417000020028160141980609170000200281601405ccb00c700002002afb0140780b80c70000200281601405c060067010014ba81601405c0601580001c0018050140342b80c70000a4040160020340b83170004300401601405c1880c7
  | 7, 7, 9 => 0x20580360140340b844700000c028160141180680c70000201080a01a0780b80c70004f40400502c0280900c7000020029a3014514d100c7000014078160140340609170000200296202c0280b80c70003b40280101a05c3400c70000a40407000a0580080d70000203c01614e0340b80c7000020028160143480b80c70004300407000a0580500c70000200281601a3881700c700002002816014bf00b80c7000020028160b20340900c70000215585e02c0280680c7
  | 7, 7, 10 => 0x2002816014034bc09170000200500d0ae0c43380c70000a4028160ca0280681770000143d80a01a05c0605170008bc1480800a0580500d70000140b00102e1343400c7000754028161940343200c700002002816014214060917000020028160020348f80c7000014668160144380b80c70000200281601405d7e81570000200291d01405c26841700000c028160280280680c70000200281616c0343989170000203c0050020780b80c70000200280a4ba05c2b80c7
  | 7, 7, 11 => 0x200100a01a05d8080c7000020029e10140780b80c70000140b00a01a05d802ff70002c00b00a01a05c3404470000200b00a01a05d7f00c7000014d180a01a6883400c70000000180502c0280601560000200b0b614e0340b87370000146681601405c0601570000202181601405c2680c7000014150160140482680c7000020028160141340609170000200b0012860340b80c70000200280a2e40780b80c70000200280a03c1902b80c70000200284f0140340b80c7
  | 7, 7, 12 => 0x400504e0280b80c6000020028160141980b80c70000200b02101405c2680c70000140b00a19605c3400c7000021520160140340b80c7000020bf0020140343200c70000200b00a01a3881880c70000200285201405c2680c7000020029840680780b80c70000200b11001a05c1880c7000020028160021b80b80c70000a40400546c05805017700002002b020140780b80c70001c00b0020140343400c70000a4040050040280f017700002002a6500205c2680c7
  | 7, 7, 13 => 0x200280a01a15c0609170000203800502c4400680c70000200281709a0b82b80c700002002802002034060917000020028160140358200c70000200280a02e15c0616870100141501600205c0601580000200287b0140340b8517000020028160660ac0b80c7000020028be0020340609170000140080d02e15c3400c70000200291d03c05c1700c70001c001816014034ae00c70000a40400502c0040f01770000140b00a01ac0c3400c70000200b00a14e05c2680c7
  | 7, 7, 14 => 0x200280101a0880b80c70000a40400502c1640681770000200280a04a05c2b80c7000020028160020480601570000200282c0140343200c70000141501601405c2701570000158300a03c05c3400c70000200281660a0340b80c7000014078160140340b80c70000200281601a3c01709170000200281601436c0b80c70007a0028160140340b80c70000a40400502c028068c670000202180a01a05c2b80c70000141500a01a0482b80c70000200282301a05c060417
  | 7, 7, 15 => 0x200282301a0780b80c70006b40180502c0280680c70000201080a01a05c2b80c7000020028160143740b80c70000201b8160141180680c70004f41480800a058050177000020bf0020760340b80c70000200180502c0280680c7000b600180502c0280680c7000020029840140783200c70003701480800a0580501770003b4040050020343b00c70000201e8160040280680c70005f80180502c0280680c70000200281616c0340b87370000201c0160140343200c7
  | 7, 8, 0 => 0x208e80a03c05c1880c70000218500502c0280680c70000200280103c05c3200c7000014668360140340b80c7000020028160141a80b80c70000200281601405c2680c70000a40400502c0343202e70000140b00a01a0498480c7000020028b90140780b80c70000200b00d05c0c40609170000140b00a1f005c3400c700002002816014c200b80c70000200281601405c4280c7000020050a701a05c2b80c700002002816014c1c0b80c70000f4028160140343400c7
  | 7, 8, 1 => 0x20028161b00343200c70000200280a03c05ce080c7000020028162200780b80c70000203800502c0280691970000200b00a01a3c018891700002002816014c300b80c700002002a2e0140780b80c70003b40287b0020340b80c70000200280a01a05d2e30b700000c028160145180680c70000200501709a15c1880c70000200281608a05c2680c700000c028160140040680c70000a4040054940580500d70000a4040052720580500d70004301480800a0280b8577
  | 7, 8, 2 => 0x200281600203406032700002002b0f0140340b80c70000200280a01a05c2b80c70000a40400503a0280b80c70000203805002c0280680c70000200281604605c2680c7000020028020020340b80c70000a40400502c0280693a70000203800523a0280f00c7000020028be0020340b80c700002002816014c380b80c70000200b00a01ac343380c70000200280a0c815c0601570000200281600205c3d00c7000020028160140787100c7000000018160040280680c6
  | 7, 8, 3 => 0xa404016014034320317000020029b701a05c1700c700000c02816014034060417000020029af0140780b80c7000c40028160140340b80c70000140b00a08e05c3400c7000020028160ba0343200c70000200299c0020780b80c7000020028160020345080c700000004005002078060916000020028160144842680c7000020380050141342b80c7000620028160144503200c70000200281601a3dc1700c700002002a610020340900c70000200297109605c2b80c7
  | 7, 8, 4 => 0x20028160143ac0b80c70000205d8020140780b80c70000200b00d02e0b81880c70000200280a2040340b80c70101c002816014328060158000020b98162e40340b80c70000a4040052940280f01770000a40400502c0040b81570000140b00a0ea1b80b80c700002002b110140340b80c70000200284501a05c2b80c70000200b00a02e0c4d400c7000754028161940343880c70000202f0160020340b80c70000205a80502c05c1700c70000140b00a01a4840900c7
  | 7, 8, 5 => 0x200100a01a05c06178700002002816014048061687000c4c028160140340b80c70002f40400502c0341700c70000a43800300a0580500d70000200280a01a4842b80c70000140b00101a0483400c7000620040050580280b80c70000200281603c0b80609170000218900502c0280b81570000200282301a05c2b80c70003b40287b0140340b85170100140100a01a04806041800000c028160140340f00c7000978040052940280681770000200291d014034090417
  | 7, 8, 6 => 0x200291d01405c2400c70000140b00a0c81343400c70007540281619405c2680c7000020028160140940900c70000200b00a01a3dc1880c70003b40180502c0280680c7000020028160145582680c70000200281601405cec80c7000020028163b00340b80c70000200288801a05c1700c70000203800502c0341700c7000020218160140340900c70000200281601439c0680c70000218a80502c0280680c70000200281601405d8a00c7000020028160241341700c7
  | 7, 8, 7 => 0x140b00a04405c3400c7000020028162ee0280680c7000020028165960340b80c70000200b00a14e0340900c7000020028160141880900c70000140b06501432c0b80c70000140b00a01a1a00631670100141500a0020780b80c80000200b0210140340900c7000020028160140787809170000205a81601405c1880c70000200281614805c060157000020028160020340b8517000020028520140340900c7000020028d80020340b80c70000200280a02e15d3f00c7
  | 7, 8, 8 => 0xa40400502c0287a0177000020028162f20340b80c7000020380160145702680c7000020bf00201405c2680c70000200280d0240b82b80c70000200280a0020780900c70000200280f02c0280680c7000020028160022280b80c7000020028160141b83200c7000020150020140780b80c70000140b3180140340b80c7000020028160660343200c70000158b8160140340b80c7000000040050020780b80c600002002a490020340b80c70000a80b00a01a0ac0900c7
  | 7, 8, 9 => 0x140500d0c815c3400c70002f4040160140341880c70004301480800a058050127000754028ca01a05c2b80c70000a40400502c0280f0647000020028160143880601570000200b00a03c0c40609170000140b31c1940340b80c70000200280a01a5582b80c700002002816014c6c0b80c70000200281602e0b82701570000a4040160140341886770000200281622005c06015700002002816014c680609170000205a87000a0580500c700002002b190140340b80c7
  | 7, 8, 10 => 0x20580160b20340b8447000020028160b22f00b80c70000204400a01a05c1880c70000200281663c0280680c70000203800502c4140680c70000140b00a1140483400c7000020380160140341880c7000a5c028160140340b80c7000020028162f60340b80c70000210100502c0280680c70002fc0287b0140340b80c7000020580160140346304470000200b00a0241341880c70000200280101a05d8e80c7000020028160a412c0b80c70000200287b01405c060067
  | 7, 8, 11 => 0x2ac0180502c0280680c7000020028162e212c0900c70000203800a01a5702b80c70000200b0a701a05c0607370000140b00a01ac883400c70100141501601405c0612c80000140b00a01ac843400c700002002b200140340b80c700002002816014034a780c700000c028160140342b80c70000201c01601405c2680c7000020150160b20340b80c70000200281603c05c1700c7000020ba81601405c060157000020028160140358f80c70000200282c01405c2680c7
  | 7, 8, 12 => 0xa40400502c0280689170000a40400502c05c2682e7000015940160140340b80c70000200280103c05c060737000020028160140359380c70000a40400502c0280b96870000140b3260140340b80c7000020028160140359280c7000020380051100280680c70000140b0750020340b80c7000020028d801a15c0609170000a4028160020340b868700002002816014778cf00c700002002b2402c0280b80c70004300281601405c3400c7000020028160140359180c7
  | 7, 8, 13 => 0xa40400502c0281281770000200280a65605c2b80c70000200281605c0300a8917000020029a30020780b80c70000203c01608c0343200c7000020028160140787b80c70101700282a02c0280601580000200281601405c061f770000140b00a65405d9480c70000200500d02415c1880c70000200281608a0340900c700041c040050020340b80c700000c028160140340601570000a40404302c0280681770000201b00a01a05c0604470000a40282a02c028068127
  | 7, 8, 14 => 0x40050020c00b80c60000a40401601429c0681770000210800502c0280b80c7000020029350140340b80c70000200281601405c648157000020028160460340900c7000020028160143e40f00c70000a404016042028068177000020028270140340b80c700002002b2d0140780609170000201c00a01a05c2b80c70000203800502c0288500c70000a4040050a40280681770000140b00a0ea0359600c7000000028650140340b84160000200b00a02e0c4270157
  | 7, 8, 15 => 0xcc40281601a05d9800c70000200281601a05c1708070000203810d02c0280680c70000a40400501a05c1705770000a4040050140040f01770000203800502c028270157000020028160140359780c7000020028160141903d00c70000200b00a03c05c1880c70000202f0160f20340b80c7000020028161b005c2680c700002002816014c680b80c7000020380020140780b80c70000219700a01a05c2b80c7000020028160140883b00c70003b40287b0140343200c7
  | 7, 9, 0 => 0x20028160020343200c7000020028880140780b80c70000202f0160140343200c70000203800502c0280f00c70000a40401601405c26831700002002b330140780b80c700000c02816014034060327000020028160ba05c2680c70006200400502c0cc0b80c7000020028160141200609170002f40400502c0280f00c7000020028160145902680c700000c0298402c0280680c70007680281601405c063327000020028160143c00a89170000200280101a05c270417
  | 7, 9, 1 => 0x200b13401a05c1880c70000140b00a02ec003401570000a80b00a01a05c0615a7000020028d801a05c2b80c700002002b370140340b80c7000020028160140359b00c70000200281666a05c06101700000c028160020340b80c70002f41480800a0580504d70000140b00a01a3883400c70000200281621c05c1700c70000a40400502c0283201570000200281601405c0633470000200b00a0620300a89170000140b11001a05c3400c70000200281606005c1700c7
  | 7, 9, 2 => 0x20028160143f80b80c7000000040050680780b80c6000754028161940340900c70000200281602e0b80601570006200280a22805c2b80c700000c028160143280680c7000020028020760340b80c70000200280a2c80342b80c70000219d01608c0340b80c700002002a4d01a05c4a00c7000020028160140340bb3970000a40407000a0580504d70000a40400502c5c42581770000a40400502c028068177000020028166700340b80c700002002842014034060917
  | 7, 9, 3 => 0x200280a02eaa02b80c700002002b2d0140780b80c70000203800502c4d00680c7000cf0028160140340b80c7000020028166760340b80c70000200b00a01a05c1888070000a40400a01a05c2b83170000200280201405c0600670000a40400502c1140681770000200280101a0302089170000200280a03c0482b80c7000020029f601405c061687000020c38160140340b80c70002a4028160140342709170000200285d01a05c2b80c7000020f080101a05c1880c7
  | 7, 9, 4 => 0x20028160143dc0601570000a40400502c08c068177000020bf0020140340900c7000020028160140343205170000200281600205c0600670000200281601a0b80611170000200281667c0280680c7000020028164380280b80c70002f41480800a0280685770000200280101a05c0633d70000209e01605605c1700c7000020028160146c80601570000200281616c1b80b87370000202e00502c0040680c70000200281601447c2680c700002002816014034190737
  | 7, 9, 5 => 0x200b00a21c05c1880c700002002b420140780b80c7000021a08160140340b80c70000200b00a06005c1880c7000020028880140340b8807000020029b501405c0601570000200280a02e15c062ad70000a40400502c0280692170000140b00d05c1a00609170000203800502c0280688070000a40407000a02806857700002002b400140780b80c700002002aac01a05c2b80c7000020028160140357900c70000200280101a078060917000020028160140340bb3f7
  | 7, 9, 6 => 0x203800502c0281800c700002002816014d1c0601570000200b00a02e0c40601570100a80100a0020340b80c80003b4040050020340609170000200282c0140340900c7000d18040b002c0280681770000200284f01414c0b80c70000200280a01a47c2b80c70000148e80a03c05c3400c700002002816014035a280c700002002b4402c0280680c70000200280a01a05da180c700002002816002bf00b80c70000200281601405c2400c70000200281606605c2680c7
  | 7, 9, 7 => 0x2f40400502c028060157000020028162200343b00c7000020028420140340b80c70000200b06901a05c1880c700002002816014035a500c7000020029840140780900c70000140b00a01a3c034091700002002816014d240b80c70000209e03802c0280b80c70000203800502c0288700c70000201c0160140340900c7000020028160140340bb4870001e00180502c0280680c7000020028160020343380c70000140501709a15c3400c70003b4040430020340b80c7
  | 7, 9, 8 => 0x200281628c05c1701570000001680300a0580500c600041c150160140340b80c7000020028012e40780b80c70000201b80502c0280680c70000200284f0020340b80c70000a40400502c0340902e70000200283301a05c2b80c70000200283601a05c1700c70000202f04f0140340b80c7000020028160020343580c7000020028160141100a8917000020028162680780b80c70000200281628a05c1700c7000014150160140349500c70000200281601405da580c7
  | 7, 9, 9 => 0xa4ea80502c3280681770000580500d0621a0060917000020029c90020780b80c7000020380051720040680c70000a40400502c0280695670000200293e0140340b8417000020029f60140340b80c70000200280101a05c0604170000200288801405c06015700002002b4c02c0280680c70000200280a03c05c3d00c70000200b00a01a0c4061117000020028160021340609170000200280a0dc05c2b80c70002a4028160140340b84e70000203800502c028060157
  | 7, 9, 10 => 0x20028164060340b80c70000202f0160141980b80c70000209e07002c0281580c7000020028160140345680c70000200281601405da700c7000020028160140780b88070000a4040050140780b857700002002abb01a05c2b80c7000020580160140342209170000140b00a0ea0343200c70000200291d01432c0b8417000298040050020780b80c70000000284f0140340b84e60000a4028160140343206870000200280103c05c0900c7000021a68020140340b80c7
  | 7, 9, 11 => 0xa40417e0040280681770000200281601a05da887370000140b00a6a00340b80c7000020028160020343880c70000200280a02415c0601570002981501601a05c1700c7000020028161b00340900c70000200281601432c0609170000140b00d02e0b83400c7000020028160142300900c70000200281601a1904a00c70000200280101a0780b80c7000020028160021980b80c700002002b4f0140340b80c70000203c01608c05c2680c70000200280a0020340b8517
  | 7, 9, 12 => 0x2002816002034060727000014d787b0140340b80c7000020028160f20343200c70003b4040050020340b80c70004780400502c0341700c700002002b520140340b80c70000140b00a01a05d6500c7000020028160ba0340900c70000200b00a28a05c1880c70008dc0400502c0280680c70003b40287b01405c2680c7000620028160144500900c7000020028e30140340b8417000020028160680343200c70000200280101a15c0609170000a40407002c0280695c7
  | 7, 9, 13 => 0x200281601413406032700059c0287b0140340b80c700002002b540140780b80c70000203c04601a05c2b80c70000200280101a2e80b80c70000219d0160140ac0b80c70000200180502c0040680c70000200285201412c0b80c70000200281601443c0b80c70000200281601405da980c70000140b00a01a3dc3400c70000200b00a28c05c1881570000a4040160140340903170000201b00a01a05c1880c70000200b02101432c0b80c70000200100a03c05c060447
  | 7, 9, 14 => 0xa4040053080280f01770000203800502c028a280c70002985a82a02c0280b80c70000200287401a05c1700c70000140b00d2420b83400c70000000400501c0340b80c60000a40403802c028068177000020028166ae0340b80c70002d40281601405c3400c7000021ab00502c0280680c7000020028160142842680c70000200b00a01ad541880c70000200281600205c4280c7000020028160140340b8ef70000200280a03c05d0700c70000a404005058028068177
  | 7, 9, 15 => 0x20028160142f00b80c70000200280a59205c2b80c7000d70150160140340b80c70000200281601407806111700000c028160140343200c70000580500d02e0c43400c70007540281601a05dad80c70000200287b03c05c1700c7000020028166b40340b80c700002002816014035ac80c70000203800502c028a301570000200281600205c2680c70000200280101a05dac00c70000203800506c0280680c7000020028160143e00609170000202f01601405c2680c7
  | 7, 10, 0 => 0x140b00a0241343400c700044c0400502c0280b80c70000200280a01a15c0603270000200281626805c060157000020028160140495880c70000200280a0e80347b80c70002f4028160140343400c7000020380160040280680c70000140b00a22805db080c700002002b600140340b80c70004300400502c029af81770000140b00a03c1a00609170000140b35e01a05dae80c70000200284216c0340b80c7000020580160140340b84470000200280a02e1e82b80c7
  | 7, 10, 1 => 0x202f00a01a05c2b80c7000020028f802e0b82b80c7000020028160140358180c70000200280101a0c00b80c7000020029710020780b80c700002002ad001a05c2b80c70000144400a01a05c3400c70002983802a02c0280680c70001c0028160140343400c70000205801608a0340b84470000200281601a05db100c7000478040160140341880c70000200b19c01a7301880c70000200281601432c0b80c70000200280a01a2842b80c70000200280101a05c4a00c7
  | 7, 10, 2 => 0x20028160141b80900c70000200281601405c06366700000c028163380280680c70000200281601a05db280c7000020028166c80340b80c7000020028160660340900c70000200281601405c4001570000200b00a01a05c3e80c70000a40400501405c2b8157000014668160140340609170000a40400502c360068177000020028160760343200c70000200280a01a05db180c70000200281601a1d81700c7000020028162520341700c70000200280101a05c2b80c7
  | 7, 10, 3 => 0x140b00a01a05c0f80c700059c040050020780b80c70000203800502c5240680c70001e0028160ea0340b80c70000a4c400502c0288a01770000a40400502c028b200d70000200281601411c06091700002002b060140780b80c700002002816014034288b770000200281601405c2685170000200b00d02e0601880c7000020028160141900600670000200280101a05c0630b70001700180502c0280680c70000200507401a05c1880c70000580500d2420c43400c7
  | 7, 10, 4 => 0x140b00a02e1a02701570000201e80502c0280680c7000da00180502c0280680c700002002b670140340b80c7010014150160140480601580000200281604632c0b80c70000200281633e6781700c70000140500d02415c3400c70000203d80a03c05c1880c70000143d80a01a05d0a80c70000a40400502c0280f0127000020028360140780b80c70000148e8650140780b80c70000a40400502c17406817700002002a900020340b80c7000020028430020340b80c7
  | 7, 10, 5 => 0x200281601405db700c70000200280a01a05c2b8517000020028012a60780b80c7000020380050f60280f00c70002980b00a01a05c6180c70000200b00a01a05db680c70000200284f0f20340b80c7000768028160144500b80c70000200281601a4a81700c70000200b00a01a05db60447000020028160143e00b80c70000203800502c0340c00c700002002816014035b580c70000216b01601405c0636a7000020380050141d00680c7000da4040050020340b80c7
  | 7, 10, 6 => 0xa40400502c0280691f70000200280a11405c2b80c7000020028161120340b80c70000200284f0140343200c7000020028160f21980b80c70000000287b0140340b85160000200281644212c0b80c7000020028162685140b80c7000298150160140780b80c70000200b00a01a1d81880c70000200b1290140341880c70000204300502c0040680c70000140b0b60ea0340b87370000200283401a0780b80c70000140b00a03c05c3400c7000020050f802e15c1880c7
  | 7, 10, 7 => 0x140b00a0d00300a89170000200280a01a05db880c700002002816014dc00b80c7000020028160149640680c70000200281601a0b9b780c70000200b00a33e6781880c70000000180502c0280680c6000014668160140340b80c70000140b06501a05c1700c70000140b00a0ea05c2680c7000020028160140300a91170004780400502c0280f00c7000020380050143e02b80c700002002816338078e600c70000a40281601405c2686870000203c01608c0340900c7
  | 7, 10, 8 => 0x200280a0e80780b80c70000140b00a03c4843400c70000200b3750140340b80c70000a40400502c0cc0681770000200b00a01a4a81880c70000140b13401a05c3400c70000200281602e1344a00c70003b40287b0140340900c7000020028160141983200c70000200281601411c0b80c7000dd00400502c0280681770000200b00a01a05db980c70000200280a00205c060067000020218160140880b80c700002002b720020340b80c700002002816014088060917
  | 7, 10, 9 => 0x21720160140340b80c70000200281606805c2680c7000020028160140340bb7970000200281601405c0637870002c8040050020780b80c70000203800529c0280680c700001466816014035bb80c70000203c03d02c0280680c7000020028160140483d00c70000200281603c05c0c00c7010014150160140340603280000146681608a0340b80c70000a40400502c0283701770000200280203c05c1700c7000020028160146780637670000a4040050020780b80c7
  | 7, 10, 10 => 0x140b00a01a1a1be00c70000200281616c0343207370008780280a01a05d0e80c70000200281601405c9180c7000020028160f205c2680c70000140507501a05c2b80c70000200280103c05ce600c70000140b00a01a05c3408070000200287b01405c2400c70000a40280a01a05c2b86870000200280a01a05dbd80c70000200281601405dbd00c7000020028360144380b80c7000020380160020341880c7000978040050020340b80c70000200280a03c05c0d80c7
  | 7, 10, 11 => 0x200281666a12c0b80c7000020028160142143200c70000b40180502c0280680c70000200280d02e2502b80c70000a40400502c0280901570000200283601405c060157000020028160140340637f70000200281601a3181700c700002002aa50020340b80c7000020028166fc0340b80c7000020028160020340900c70000202f0160140340900c70000200281611e0340b80c700002002b7d0140340b80c700000c028160144540680c70008a43800502c0280680c7
  | 7, 10, 12 => 0x4f40400502c05c1700c70000140b0930140340b80c7000020028160141902680c70000140b00a21c05c3400c70000200283401a05c2b80c70000200280a01a689c080c7000020028160140783b00c70000200280a01a05cae80c7000020028162520280f00c70000140b00a06005c3400c700000c028160140340607370000583280a01a05c1880c70000a40400502c0040689170004300400502c028060917000021c000502c0280680c70000213180502c0280680c7
  | 7, 10, 13 => 0x20028160140880b80c70000140b00a02e1a00601570000200281670e0340b80c70000a40407802c1180681770001c0028160ca0280680c700002002816014e180b80c70000201c01601412c0b80c700002002b850140340b80c700002002b840140340b80c7000020028160140340631670000200287901a05c2b80c70000200100a03c05c1880c700002002816014e0c0b80c700000c0281601405c2680c700000c029a302c0280680c700002002816014034403827
  | 7, 10, 14 => 0xa80b00a01a048060447000020380050040280f00c70000200293902c0341700c700002002b890140340b80c700002002816014034090517000020028be0020343200c7000020028160140340f80c70000203800502c0281901570000200b00103c05c1880c70000200281612c0340b80c70000200281624a034e600c70000200284208c0340b80c7000e200400502c0280681770000200281601405c0610470000140b07b01405c2701570002981501601405c060157
  | 7, 10, 15 => 0x140b00a01a1a00611170000202e00502c0282680c700002002a4d03c05c1700c70004780400502c0280601570000200b00a01a3181880c70000200281607605c2680c7000020028163387300601570000140b00a01a05c4c00c70000200280a01a1902b80c7000020028164500780b80c70004f00b00a05605c3400c70000a4768050f6028068177000020028020020343200c7000020028160140789500c70000200281602e0b92580c70000001480800a074050176
  | 7, 11, 0 => 0x200281601405c0638e7000020380160980280680c70000a40400502c0280683270000200281601a4e81700c70000200281616c11c0b80c70000200284f0141980b80c70000203800502c0040f00c7000170028160140340900c70006200281601405dc680c700002002816014035c600c70000200b05901a05c1880c700000c0280a01a05c2b80c70000140b00a3f205c3400c70000200280a01ae2dc500c70000a40400502c0280b87a70000140b00a5040340b84e7
  | 7, 11, 1 => 0x200b00d0c80b81880c70000a40405e02c028068177000020218162200340b80c7000020028160020344e80c7000020028160140359100c70000202f0160140344e80c700002002816220034060917000020028160140359080c70000200281612a05c0601570000200281601405dc796870000200281602e0600601570000200280a0e805c0601570000140b00a2421a00601570000a40400502c028068a170004f40401601405c1880c7000020028161380340b80c7
  | 7, 11, 2 => 0x2002816014035c980c7000020028160141343380c7000021310020140340b80c70000a40400502c02806b9270000200281601a05dc8b9070004f40407000a0580500c70000000280f02c0280680c60000205a80502c3140b80c70000202e0050140342b80c70000140b0650140780b80c70000200283b01a05c2b80c70000158300a01a05d3c80c70000203800502c1640680c70000a40400502c0040681770004300400502c0280b80c7000020028160149140b80c7
  | 7, 11, 3 => 0x20028160141ac2680c7000020028161b03e00b80c70000200280201405c2400c7000824028160140343400c7000020248160140340604e70001c00180502c0341700c70000140b00a0ea0340900c70000140b00a28c05c34015700000c028160140349780c70000a4028160140340906870000141b00a01a05c3400c70000203c04208c0340b80c70000200b24701a05c1880c70000140b00a28a05c3400c70000209c8160140341880c70000200280a02e15c060067
  | 7, 11, 4 => 0x200281600205c2400c7000020028161480340b80c7000e698900502c0280681770000a80b00a01a05dcc80c70000200281601a0484a00c70000200b00a01a4e81880c70000200281648c0340b80c7000020028167300340b80c700002002816014035cb80c7000020028160141d80601570000200280101a05c0605170000200281672c0340b80c70000200281672a0340b80c7000020028162520280601570000200284f01405c2680c700002002816014035ca00c7
  | 7, 11, 5 => 0x200291d0140780609170000200b00102e0c4060157000020028160b20780b80c70000200282c11e0340b80c7000021ce80502c0280680c7000020028160a80340b80c7000020028160144c00b80c70000200b04501a05c0604470000200b00a01a05dce39b7000020028160140786300c7000020028160680340900c70000200281601467c9780c70000a40400502cb800681770000200281601432c8f80c70000200280a01a15c3380c7000000040050020783200c6
  | 7, 11, 6 => 0x200280a03c05ca080c70000203816302c0280680c7000020028167400340b80c7000020028420020340b80c7000020028160140347100c70000200280a09a15c060917000020028160144a8060157000020028162200340b80c70004301480800a0584f01770000200281601405dcf80c70000200280a01a05dcf00c70000200280a01a1ac2b80c7000020028160141c42680c70000200280103c05cae00c70000a40400502c028450177000020028160f20340900c7
  | 7, 11, 7 => 0x478028160140343400c70000200281601405d8001570000140b07501a05c0607370002f40400502c0280689170000140b19c01a7303400c7
  | 8, 0, 0 => 0x200293902c0280681701900000400502c0280681749c0320000081600140b00a01a03048c0000100140b00a02e6782680c80006200400502c0280686401900000400502c02806ba302e03200000800a0580532a01a05c0640000100580500d61a05c1880c8000020028167440280681701900000400502c0280681760003200000502c0280681e02e1a00640000100140b00d02e1901700c8000021d080502c028068170190000040050540580500d0c803200000800a0280681705c15c0640000100140b00101a05c0c00c8
  | 8, 0, 1 => 0x400523a0280f017018e0000400502c2d80684b02e0320001880100140b00a33e05c0640000100140b00a01ae940900c8000020028160141140681701900000400502c1ec0500d02e03200000800a6100b00a02e0300ac0000100140b00a01a11c0b80c8000020028163380340b82e01900000000800a0580682e018245c000080f00140b00a03c05c0640000101700282a02c0280680c8000020028162e20282581701900000400502c029d200d02e0320000ed00a0580500d02e1a00640000100140b00a01a05c0618a8
  | 8, 0, 2 => 0x20028160ca0280681701900000407000a0580500d0c803200000800a0580500d02eca40640000104f0028160020340b80c80000216b00502c0280b80c02b0000040054ca0580501709a03200000800a058051de02e0300ac0000100140b1170020340b80c80000200281601408c0681701900000000800a0580500d1e0245c0000800a058053a601a05c0640000100140b00a01a6fc0b80c80000000400501405c26857018e0000400502c2d80500d01824600000802c028068170c80c40640000100140500d02e6782b80c8
  | 8, 0, 3 => 0x205800502c0280681701900000400502c0280682b024032000000052020028160140343238000000200b00a01a0c4060917000020028160140343204d01900000400502c029d400d02e03200000800a2f80b00a01a03048c00000a0580500d02e15c3400c8000020028164420280681701900000400502c029d380d02e03200000802c2d8050a701a05c0640000e000c028160140340b80c800002002816014b1c0681701900000400502c0040681701811200000800a0580500d02e8740640000100140b00a19405c060158
  | 8, 0, 4 => 0x20028160140340902e01900000407000a058ce00a01a0320000ed0100140b00a01a1d8064000052020028160140340b95c800002002baa02c0280681701900000000800a0580681705c031c000081600140b04501a05c0640000100140b00a01a0880b80c80000140b00a01a05c3400c02b0000040160140340b8314860320000a90100140b00a01a0480640000100140b0020140340609180002ac028160140340b86801900000413c00a0580502b02e03200000800a0580500d75205c064000010058ce00a01a05c1880c8
  | 8, 0, 5 => 0x20028160140340b8d501900000400502c028068f00c80320000080f00140b00a02e0300ac0000100140b00a03c05c3200c8000da00407000a0580500d01900000400502c02806b5f02e0320000000100140b00a01a3dc0638000100140b00a1140340900c80000200b00a01a05c1886701900000400502c2d80500d02e03200000800a0580500d02eb300640003aa0140b00a1940340b80c80000200281601467c0b84d01900000400502c028069b002e03200000800a0580500d57205c0640000100140b00a7560340b80c8
  | 8, 0, 6 => 0x200291d02c0280686401900000400502c0280680c09c2460000000100580500d02e0c40638000100140b00d02e0b8060738000021d680502c0280681701900000400502c0280bb8f09a03200000800a2f80b00a01a05c0640000100140519f01a05c2b80c80000200281666a0280681701900008600800a0580500d02e03200000800a0580500d30405c0640001da0140b07b0140340b80c8000020028160140340bb6c01900000000816a0140b00a02e031c000053080580500d02e1a0064000758020028160140340b80c8
  | 8, 0, 7 => 0x140b00a1940340b86801900000000800a0580501209a031c00029152020028160140340bc00014c014150160140340b80c8000020028160140340ba3f01900005480800a0580500d13a0320000050540580500d02e0480640000100140b3ae0140340b80c80000a40400502c0280682b02f0000000bd0100140b00a01a031c0000800a058ce00a03c05c064000010014d181601a05c1700c80000000400502c0280f00c122e000040054c20580500d02403200000800a0a80b00a02e1340640000100140b0020140340b80c8
  | 8, 0, 8 => 0x20028160145180693a0190000041a302c028068170620320000000100140b00a02e1380ab8000101c0028160144540680c80000000400501403409057018e000040160140340b8310181ce00000800a0580500d02e030ad40000100140b00a01aec00b80c80000200282a0140340b85701900000400502c0295500d02e0320000290100140b00a01a05c1740000100140b00a01a05c063af80006200400502c0280b84d01900000400502c028068175ae0320000000100144400a01a05c0638000000203800502c0280680c7
  | 8, 0, 9 => 0x209e00502c0280686401900000000800a0580501e02e031c0000800a9240b00a01a05c0640000100140b00a08c034060918000020028160140340b80c76300003c00502c028068170d003200000800a058050170c80300ac0000101c0028160140340607380000200281608c0342581701900000400502c0280681701813a00000802c7980500d02e0c40640000100140b00a01a05d8480c80000203800300a0580500d01900000400502c3600500d02e03200000800a0580500d02ee700640003100200280a01a05c2b80c8
  | 8, 0, 10 => 0x20028163380280b80c02b00019880800a0580681705c0320000000100140b00a01805448b8000100148e80a01a05c060418000020028160140340bb1d0190000000290100140b00a02e135c0000800a0580500d0c803088c0000100140b1250140340b80c80000a40400502c0280681733d0000ea80800a0580080d02e03200000800a059d900a01a05c0640000100140b00a01a1900604480000203800502c0280b84d01900000400549a0580500d02e0320000080e0014d18160140340640000100140b00a0ba0340b80c8
  | 8, 0, 11 => 0x41c0400502c0280681701900000400502c028068175440320000000100140b00a01a05c4038003e8020028160140340b80c80000001480800a028068170aee000040050140340b84d0ae03200000800a0580501e02e03039c0000100140b00a3b60340b80c80000200291d0140340f01701900000400502c0040681706203200000800a0580500d24205c0640000101c00280a01a05c2b80c8000020028162940280681701900000400502c028068176600320000000100140b13401a05c0638000100140b00a33e0340900c8
  | 8, 0, 12 => 0x20028160020348a01701900000400502c0340b81205c0320000000100140b00a21c05c0638000105f8028160140940b80c8000020028160140340ba5c01900009e80800a058050170180560000000100140b00a06005c063800010014150160140340900c80000213880502c0280b84d01900000417e00a0580500d01824600000800a0580503301a05c0640000100140b00a08c0340b80c8000020028160020340b86801900000400502c0287801709a03200000800a68c0b00a03c05c0640000100140b00a1e005c4280c8
  | 8, 0, 13 => 0x20150160140341581701900000400502c0040684b02e0320000082e60140b00a01a05c0640000100140500d1e005c2b80c800002002816014034f60170190000148086240140b00a01a05e0001880104f00281601405c064000310020028160140340900c80000000400502c0280b80c02ae000040053460589a00d02e03200000502c028068170c81a00640000100148e81601405c2680c8000020028160140340b84e08300000407000a0580500d25e0320000a60100140b00d02e0b80640002180a40400502c0280b80c8
  | 8, 0, 14 => 0x205a80502c028068170190000040160140340b81206203200000800a058053b401a05c0640000107840b00a01a05c1880c80000203c01601411806817019000002816338028068170d003200000000a0580500d0d003048b8000100148e80a01a05c2b80c800002002816014ecc0681701900000400502c1300500d02e03200000800a0580502b09605c064000000020028160140340611170000000413c02c02815817018e0001480800a0580519f01a05e00000800a0580514601a03048c0000100140b00a002034060918
  | 8, 0, 15 => 0xa4040050540580500d02f00000407000a0580500d02403200000800a9ac0b00a01a05c0640000106b4028160140340b80c8000020028160020340b92401900000400502c02806817018cf600000800a058050170181cc0ac00056a0a40400502c028068178000020028160140340bb610190000042d800a0580500d02e0320000082fc0140b00a01a05c06400000a0580500d02e1a17600c800002002816014ed4068170190001ae00800a0580500d02e0320000a60100580500d02e0c40640000100140b00a01a030208918
  | 8, 1, 0 => 0xa4c400800a0580500d02f00000400502c0280080d02e03200000800a0580501709a0302240000100140b17101a05c1700c800002002816014034323b60190001cd00800a0580500d02e0320000000100140b00a28c05c0ab8000100140b0b60141b80b80c80000001480800a0580500d024e0000000800a0d80500d02e031c000082780140b00a02e1340640000100140b00a01a0482680c80000000400502c028a2817018e0000400502c0280681e01824600000800a68c0b00a02e0300ac00014c0203800502c0280680c8
  | 8, 1, 1 => 0x203800502c2e40500d01900000400502c0280686406203200000800a0580500d02e1380ac000010014b18160140340b80c8000020028160140340b80c08300000400502c028b200d02e0320000082780140500d02e15c0640000100140b04f0140340b80c80000005302a02c02806817018e000ed00800a0580500d02e03200000000a0580500d02e1a00638000100140b07b0020340b80c80003b40404302c0280681701900007680800a0580500d01824600000800a0580514601a05c0640003aa020028160140343200c8
  | 8, 1, 2 => 0x7540400502c3280681701900000000502c028069210d0031c0000800a0591080101a05c0640000100140b00a01a0780b80c80000200b1710140340b83101900005e8290100140b00a01a05e0000081600140b00a01a284064000010014d18160145140b80c80000a4040055680580500d02f00000011e0100140b00a01a031c000000100140b19c01a7300638000100140b00a01a3c00900c80002980400502c0280f01701900000400502c0280f01702403200000800a028068170ae0302240000100140b1c90140780b80c8
  | 8, 1, 3 => 0x20028160140348a0640190000028160140340b8680181ce0000080e00140b1710140340640000000200287b0140780b80c70000a40400502c0280681709b0000028160143280681701813a0000ab0100140b00a01a03048c000052020028160147cc068178000020028163800280681701900000400523a0580500d02403200000800a0580500d0ae03048c0000000200281601a05c0c00c70000a40407000a0580500d02f00000400502c028068640d00320000081600140b00101a05c0640000000200280a0e80340b80c7
  | 8, 1, 4 => 0x400502c02806876018e000041b60e00140b00a01a0320000000100140b1290140340638000000200280a1f005c2b80c7000020028160140340bb580190000028160140340b86832403200000800a0585b00101a05c064000010015db8160140340b80c8000020028160140342586401900001480800a0580681705c03200000800a0580500d02ea580640000100140b00a01a2e80b80c8000014d18160140340b86801900000400502c0280680c02a24600000800a0580500d02ed440640001da020028160140340b80c8
  | 8, 1, 5 => 0x2002816014034180170190000ea80800a0580500d0e203200000800a058b880a03c05c0640000000200b00101a05c1880c7000020028be02c0040681701900000000800a0580519f33c031c0000800a0580500d02e25006400005202002816014034780178000020028160140340baf80190000043ba00a0580500d02e03200000800a6100b00a01a03048c000010015dc8160140340b80c8000020028160140340b80c51900000400502c0340b9cc05c03200000800a0580500d06219c0640000100140b00a01aee00b80c8
  | 8, 1, 6 => 0x407000a0580080d018e0000400502c3280684b02e0320000290100148e8160140340bc0000100140b00a0f20340b80c8000020028160140340b80c61700001480802c028068170620320000082780140b00a01a0480640000100140b00101a05c0609180002ac0400502c0280681701900005300800a058050170180560000000100140b00a01a4a80638000100140b00a02e048060158000020028160140d00681701900000400502c0280690e02e03200000800a0580500d02e15c0640000100140b0020020340b80c8
  | 8, 1, 7 => 0x209e0160140341581701900000400502c7400681705c0320000290101c0028160140340640006d2020028160140340b80c8000020028160020340b9a20190000040160140340b9cc06203200000800a0580501709a9c00640000101c0028160140345680c8000020028160142c40681701900005e8290100140b00a01a03200000800a058050ca01a03048c000010015480160140340b80c80000200284302c028068170190000b380800a0580501e02e03200000800a0580500d0240302240000100140b00a01a05c060158
  | 8, 1, 8 => 0x6200400502c0282581701900000000800a0080501e02e031c0000800a6100b00a01a05c064000010014e58160140340b80c8000020028160140340b80c22d00000407000a0580500d39803200000800a0583d80a01a1900640000100140b00a2da0340b80c80000200281601454c0f0170190001dd80800a0580500d02e03200000000a0583280a01a05c0638000100140b00a14e0340b80c80006200400502c0288a0170190000ea80800a0580501709a03200000800a0581080a01a05c0640000100140b00a01a05d4300c8
  | 8, 1, 9 => 0x2002a2e02c0280b80c02b00000400502c0280694502e0320003be0100140b00a01a05c0640000100140b00a01a7780b80c800002002b7202c0280681701900000400502cef40500d02e0320000080f00140b00a01a03048c000000020028160020780b80c70000140b0b60141d40681701900000400502c0281d80d02e0320001d50100140500d02e15c0640000100140b31c0140340b80c8000020028160140340bbbc01900000400502c0280b84d06203200000800a0580080d02e0302740000100140b00a01a05c060328
  | 8, 1, 10 => 0x140b00a01a05c0906801900012f00800a0580500d02e0320000290100140b00a01a05c2240000100140b17101405c0601580000205800502c0280686401900000400502c0280b84d0d00320000000100140b05901a05c0638000100140b00a1940340b80c8000020028160140340bb9901900000400502c4940080d02e03200000800a0580514601a05c0ac000052020028160140780b80c80000a40413c00a0580500d02f00000400502c0340b82e39e0320000000100140b00a01a318063800010b58028160140340b80c8
  | 8, 1, 11 => 0x200280a01a4500b85701900000400502c1180080d02e03200000802c028068170627940640000100140b3bf0140340b80c80000200281616c0280686401900000000800a4e40b00a01a031c0000800a058068172b80b80640000100140500d02e15c3400c80000200281601412c0b84d01900000400554a0580500d02e0320000000100140b00d0c80b80638000100140b00a22805c2680c8000020028160140780b9cc01900005300502c028068170d003200000800a028068170ae0c40640000004f40400502c0280b80c7
  | 8, 1, 12 => 0x200281616c028068170e70000040160140340b95c0620320000082e60140b00101a05c0640000000200281600205c060157000f040400502c028068170190000040050f60280681e02e03200000800a0580100a01a1900640000100140500d09605c2b80c80000000401601403432031018e0000400517c0580500d0c80320003c00100140b00a01a05c0640000100140b00a01a05cf700c80000000400502c0280693a018e0000407800a0580500d02e03200000800a0595780a01a05c0640000100143d80a01a05c060418
  | 8, 1, 13 => 0x200281601405ce600c02b00000400502c02806b0d02e0320000080e00140b00a01a5700640000105f8028020140340b80c80002a40400502c0340b82e0190000040050143e0068170ae03200000502c5c40500d02e1a00640000100140b00d05605c1700c80000200291d02c0286581701900000400502c360068170ae0320000000e000c028160140340638001da0200287b0140340b80c80000a40400502c0280b80c02b0000ea80800a0580500d02403200000802c028e400d02e0c40640000100140b13e0140340b80c8
  | 8, 1, 14 => 0x400502c0280f064018e0000000802c028068310ce031c0000800a0080500101a05c0640000100140b00a01a1900604e8000020028160146fc0b84d01900000400517c0280080d02e03200000800a0e00b00a01a05c0640000100140b00a01a05c0605180000200281601467c0699e01900005300800a0580500d25403200000800a0587180a01a05c0640000100140b00a01a0481880c8000020bf00502c0040681701900000400502c1ec0501709a03200000800a058ce00a01a03048c0000100140500d02e15dc500c8
  | 8, 1, 15 => 0x2a40407000a0580500d01900000402a02c0280681701811200000802c0280681705c0c40640000100140b0420140340b80c8000020028020140340b80c08300000407000a0580500d0560320000000100148e80a01a05c20b8000102c00281601405c2680c8000020028160140780b95c01900000400502c0280691402403200000800a0580094601a05c0640000100143d80a01a05c2b80c80002a4040160140340b8310190000040160140341581706203200000800a0580500d0241a00640000101e00281616c0340b80c8
  | 8, 2, 0 => 0x20028160140340ba6801900000400502c0280681748603200000800a028068170ae874064000010170028160140340b80c8000020028160145600f0170190000000080860580500d02e031c0000800a0580080d02e03020c0000100140b19c0140340b80c80000000282a02c02806812018e0000000800a0580500d018245c000000100140b01709a0b80638000100140b00a01a12c0900c80000000400502c0280b80c2d0e0000400502c0340b99e05c03200000000a0580080d02e1a00638000527540400502c028068178
  | 8, 2, 1 => 0x140b00a01a05ce606801900000000802c0285380d02e031c0000800ab500b00a01a05c0640000100140b00101a0780b80c8000da00400502c0280681701900000000802c0840500d02e031c0000800a0585b00a02e134064000052020028160140340b8318000020580050140340b8570190000bd00800a0580500d02e03200000800a0580500d02e888064000000020028520140340b80c70000000400502c02812817018e0001480502c028068170d003200000800a0080500d03c05c0640000101c0028160140341700c8
  | 8, 2, 2 => 0x401601405c26831018e0000400517c0580501709a03200000800a0580507501a05c064000152020028160140780b80c8000020028160146540681701900007680800a0580080d02e0320000290100140b00a01a05c3440000004301480800a0580501770000200b00a01a05ccf03101900000400502c0281581e02e0320003c20100140b00a01a05c064000116020028160140340b80c80000000400501a05c17057018e0000000800a0280081e02e031c0000800a0580504601a1900640000100140b2270140340b80c8
  | 8, 2, 3 => 0x200281601405cae00c02b0000043c300a0580500d02e0320000000101c002816014134063800000020028162e212c0b80c700002002ae302c0280681701900000000800a0580500d02e031c0000800a0580501e02e0b80640000101c002816014034cf00c80000200281601405c2680c12300001480800a0580500d22805e0000000100140b00a0c80300ab800010014d1816014034060918000020028b60140340b85701900000400502c0080501709a03200013d0100140b00a01a05c0640000100140b00a01a030398918
  | 8, 2, 4 => 0x20028160140340604e0e50000040050140340b85701824600000800a0580500d02ec040640001da020028160140340b85180000200281633e0340b82e0190000028160140340b868018bfe00000800a0080500d02e15c0640000100140b00a01a6980b80c80000000400a01a05c2b831018e0000000800a0582280d02e031c0000800a0583d80a01a0480640000100140b00a02e6882680c8000020028be0140340b85701900000406d00a0580500d02e03200000800a68c0b00a01a68806400005202002816014034258178
  | 8, 2, 5 => 0x200b00a01a05c188e801900000400502c028068170181ce00000800a0580501709a0302740000100140b00d02e0b80639080000200280a01a05cd105701900000400300a0580500d02e03200000800a0580500d02e624064000010be80281601a05c1700c80002ac0400502c004068170190001e200800a0580500d0182460000000100140b00a01a484063800000020380050140342b80c7000020028160144540681701900000400502c004068170ae0320000082fc0140b00a01a190064000000020028160460340b80c7
  | 8, 2, 6 => 0x2a40400502c0280b80c02b00000401601467c0681706203200000800a0580514601a190064000010015e30160140340b80c8000020028160140ac0b80c02b00000407800a0582300d02e03200000800a0580500101a1900640000105f8028160760340b80c8000020028163cc028068170190000040050540580681705c0320000081600140b00a01a048064000010f14028160140340b80c8000020029a302c0280681701900000400502c0045880d02e03200000800a0580501e02e6780640000100140b00101a05c060158
  | 8, 2, 7 => 0x40050140780b857018e0000400502c0280b82e01805600000000a0580500d0c81a00638003100200281601a05c1700c80002fc0400502c028068170190000001d500a0586500d02e031c0000800a6100b00101a05c0640000100140b00a01a05c0637680000000400502c02806956018e0000400502c0040681701845a00000800a028068170ae0302740000100146c00a01a05c2b80c8000020028160140340baf101900000000800a0580681205c031c0000800a0580500d02e6480640000100140b2440140340b80c8
  | 8, 2, 8 => 0x200285e02c0280681701900000402a02c028068170620320000000101c00b00a01a5700638000100140b00a02e1355100c80000000417e00402806817018e000040057920580500d02e03200000502c028068172b81a0064000788020028160140340b80c800002002816014f200681701900000400502c0280f18102e03200000816a0141501601405c0640000100140b0b60140340900c8000020028160140343200c08300000400502cf1c0500d02e0320000290100140b07b0140340bc0000101c00281601467c0680c8
  | 8, 2, 9 => 0x3b40400502c028068640190000000080700580500d02e031c000083181c0028160140340640000100140b3ae0140340900c80000a4040b000a0580500d02f00000400502c0340b82e5f20320001880100580500d02e0c40640000101c00282a02c0280680c80000000400505802806817018e0000400502c02806a9302e03200000800a0580100a01a0480640000000200b00a01a0481880c7000020028be02c0280681201900000400502c0282301709a03200000800a0586500101a05c0640000100140b00a01a0783200c8
  | 8, 2, 10 => 0x1480800a0580681705ce000040057940580500d02e0320003310100140b00a01a05c0640000100140b00d02e1341700c8000020028160140340b80c2d100000400502cbec0500d02e03200000800a0580519f03c05c0640000100140b00a02e678060158000020028160140340bb8d0190000040bb00a0580501e02e032000000010014c200a03c05c0638000101c00281601a05c1700c80000200281616c0340b80c0e700005300800a0580500d01824600000800a058050170181040340000100140b00a01a4bc0b80c8
  | 8, 2, 11 => 0x20028160140354e01701900001480800a0580500d6be05e00000800a0580500d02e30c0640000520200281616c0280681780000203c00502c0040681701900005480502c028068170d003200000800a028068174b815c064000796020028160140340b80c80000140b00a01a0ac0b8680190000040050140040681701810600000800a0580500d04a05c0640000100140b00a03c05c060068000020028160140340b80c2f10000c400800a2200500d02e03200000800a0282300d02e15c0640003100203800502c0280680c8
  | 8, 2, 12 => 0x200281601a3c00b82e01900000000800a0582e80d02e031c0010c052020028160140340bc000000620028160144500b80c7000020028160145c80681701900000400502c028068640ae0320000000100140b00a2c80340638000105f80281601405c2680c8000020028160140340900c09d00000407002c028068170620320003cc0100140b00a01a05c064000010014150160140780b80c80000140b00a01a05c1706801900000000800a0280b857018055c0000800a0280080d03c05c064000000020028161b00340b80c7
  | 8, 2, 13 => 0x200298402c0d0068170190000c400800a0580501e02e03200000800a0580500d0c80300ac000010015810160140340b80c80002980400502c0280681701900001480800a0580100a01a05e00000800a0580500d02ee040640001da0200280a0020340b80c800002002816480028068170190000040053c20580500d02e0320000000520200b00a01a05c18b8000100140b1c90140340b80c80000a40400517c0580500d02f0000040160140340b84d0620320000000100140b00a03c048063800156020028160140343200c8
  | 8, 2, 14 => 0x140b00a01a05ccf068019000002b0602c028068170d00320000290100140b00a01a05cd1400079c020028160140340b80c8000020028160145180b84d01900000400502c0280081709a03200000800a059e680a01a05c0640000105f80280a01a05c2b80c80000200281601478c0681701900000400502c5c40500d0182460000000520203800502c02806b8000100148e81601a05c1700c80000203800502c0280684d01900000400502c5c40684b02e0320000290100140b00a01a05c48c0000002f41480800a0580500d7
  | 8, 2, 15 => 0x200280a28c0340b8570190000c400800a0580500d02e2020000000100140b03301a05c0638000100140500101a05c2b80c8000020028160140780b95201900000400502c2e40500d02e03200000800a0580501709a03020c0000100140b00a02e0300a80680000200b00a01a05c189c70190000040160140347801706203200000000a0580501709a1a0063800010390028160140340b80c80000200298402c0280686401900000000800a0580500d23e031c0000800a0580519f02e0300ac000010014b88520140340b80c8
  | 8, 3, 0 => 0x200280a01a05c2b80c08300000400502c0280681738203200000800a0a80b00a02e0300ac000010015170160140340b80c8000020028160143280686401900000400502cf3c0500d02e03200000000a028068170ae1a00638000000a40400502c0280f0177000020028160140780b84d01900000411d02c028068170620320000290100140b00a01a05c2740000101c0028160140347800c8000020028160020340b86401900000400502c0282300d0240320000000100140b00a0dc05c0638000101c0028160140780b80c8
  | 8, 3, 1 => 0x59c0400502c0280681701900000400502c118068170181ce00000800a0280681e02e15c0640007a2020028160140340b80c8000020028160140340ba040190000c400800a0580501701805600000800a0580681705c030224000010014d78160140340b80c8000020028163380040681701900000000800a0580080d018245c000087a00140b00a01a05c0640001da0200281601405c2680c80000209e00502c0340b82e01900000000800a05805012018055c0000800a058b880a01a05c0640000101c00291d02c0280680c8
  | 8, 3, 2 => 0x209e0160140340b83101900000000800a058050170f4031c000290100140b00a08c0340bc0000100140b00a2a60340b80c8000000768050f602806817018e0000281601467c068170d00320000082fc0140b00a01a0480640000101e0028160140343200c80000200285602c0280681701900007680800a028068170ae0320001f4052020028160140340bc0000100140b00a03c3c00b80c8000020db00502c028068170190000000080f00582300d02e031c000290100140b14a0140340bc00005202002816014034060918
  | 8, 3, 3 => 0x400502c00406817018e0000413c0e00140b00a01a0320000000101780b00a01a05c06380800a0a80b00a0020340b80c9000020029840140340f01701900000407000a058050170180560000ab0100140b00a02e1340640000100dc028160140340b80c8000020028167a40280681701900000000800a0580500d142031c000000100140b00a01a0301938000100140b00a02e1342b80c80000200b00a01a05c1880c0890000041f000a0580500d02e03200000800a4740b00a03c05c064000010014f68160140340b80c8
  | 8, 3, 4 => 0x281601403409068018e0005800519a0580500d02e0320040050540580500d02e03020c8000101e0028161940340b80c80000200281601405c269be01900005900800a0580500d02e0320000290100140b00a01a05c0640000100140b00a01a05d0a80c8000014150160140340b86801900000400502c0280681715a03200000800a0580514601a0480640000101c0028160140340604480000001480800a0580501702ae0000400502c0280080d02403200000800a0580501709a0300ac0000100a80b0020140340b80c8
  | 8, 3, 5 => 0x20028160140340f01201900000400502c0287801701805600000800a0580080d02e03039c000052020bf00502c028068178000620028160140348a01701900000000800a0580500d02e145c0000800a058053d401a05c064000010014c201601405c2680c80000200280a01a05c2b80c02b00000433a00a0580500d02e03200018800a0580500d02e1a00640000100140b00a01a05c063d380000200280a01a05c2b80c61700000400502c028068120181060000ab0100140500d02e15c064000010d34028160140340b80c8
  | 8, 3, 6 => 0x200291d02c0280b80c02b0001eb80800a0580500d02e0320000ed0100140b00a01a0480640000100140b00a19405c2680c8000020029840140340b85701900000400565a0580500d01824600021e0100140b00a01a05c0640000100140b00a01a05deb00c8000020028160140780b80c08900000400502c02806bd502e03200000800a0580500d71605c064000000020028160142280b80c7000020029a302c0040681701900000403d00a0580500d01824600400502c028068170181382248000104f0028160140780b80c8
  | 8, 3, 7 => 0x20028161100280681701900000400502c0280b80c02a4060001d50100140b00d02e0b80640000000a4028160140340b868700002002b3302c028068170190000028160140340b84d0d003200000800a0580500d02ef600640000100140b19c0140343200c8000020028160140340b80c5ff00005480502c0280681701813a00007000a0580500d02e1a00640000100140b00a3a00340b80c80000a40400502c028a300d02f00001480800a0580500101a05e0000080e00580100a01a05c0640007340a40400502c028068178
  | 8, 3, 8 => 0x20028160140340905701900001480800a0580500d03c05e0002a30100140b00a01a05c06400000a0580500d02e1a1ae80c80002a40400502c0280681709d00000400502c0340b82e0620320000080f00140b00a02e134064000000020028160680340b80c70000201e80502c028068170190000040160140340b831018e6e00000800a0580500d0dc05c0640000000200281601a05c4a00c70000a40400502c02806817083000004005014328068170ae0320003d90100140b00a01a05c0640000000140b00a0ea0340b80c7
  | 8, 3, 9 => 0x2002816680028068170190000148ed0100140b00a01a05e0001d50100580500d02e0c40640000104f00281601405c060158000020028160140340900c02b000002816014034780170d003200000800a0580511001a05c0640000100140b00a02e0300ab328000020028160140340b9cf01900000400502c028068170188ca00000800a0580500d02e794064000000020028160f20340b80c700002002b2d02c0280681701900200282a02c028068170180564000ab0100140b00a01a0480640000100140b00a7b40340b80c8
  | 8, 3, 10 => 0x2002816428028068170190000040053080580500d0240320000087b60140b00a01a05c06400015202002816014034060918000020580160140340b80c08900000400502c0280f01709003200000800a0580500d05603048c0003aa0203800502c0280680c80000148e8160140340b86801900000400502c0348a01705c0320000000060140b00a01a05c0638000101e00280a01a05c2b80c80000000400502c02806864018e000040056840580500d02e03200000800a058050170181100ac0000100140b00d02e0b83400c8
  | 8, 3, 11 => 0xa40400502c028068170af00005300800a0580080d02e03200000800a0580500d7b805c0640000100140b00101a05c0900c80000000400502c0280b80c00ce000040160140340b8310d003200000800a0580500d02ee940640000100140b00a01a5600b80c80000203800502c0280683101900000400502c028068170f403200000001017002816014034063800000020028160760340b80c7000020028160025c80681701900000400502c0280682e01824600000800a0580684b02e0b80640000100140b00a3900340b80c8
  | 8, 3, 12 => 0x200b00a01a12c0b83101900000000800a0580500d0ce031c002300100580500d02e0c40640003aa020028160140780b80c80000a40400502c0280681702b00000407000a0580500d0d00320000290100140b00a01a05cffc000010f74028160140340b80c80000200281601405c3204d0190000040053460580500d0c803200000800a058050ca01a0480640000100580500d22805c1880c80000200281601a05dc882e0190000028166bc028068170d0032000029156020028160140340bc0000100140b00a01a190060738
  | 8, 3, 13 => 0x200280a01a05c3205701900000400502c0280f0170620320000000100140b00a09a03048b8000100140b00a01a05d0700c80000140b00a01a05c3400c08900000000800a13c0500d02e031c0000800a059aa00a01a05c064000000020028160140343580c7000020028160140340bafd0190000043df00a0580500d02e03200013c00a0580500d02e1a00640000100580100a01a05c060448000020028160140340b80c7bd00005480800a0580500d02e03200000800a0580500d05605c0640000101c0028160140348a00c8
  | 8, 3, 14 => 0x20028160140340ba0801900000000800a0580500d0e2031c0000800a0580508a01a05c0640000100140b00a03c05c3400c80000000400502c02833017018e0000400502c0280681742603200000800a0592b80a01a05c0640000101e0028160140340900c8000020028160f60340b82e01900000400502c028068177c203200000800a0586500d02e03039c0000100140b00a01a05c1700c80000a4040053080580500d02f00000407000a0580500d09603200000800a058ce00a02e134064000010f80028160140340b80c8
  | 8, 3, 15 => 0x205800502c0340b82e01900000400502c0280f04b02e0320000000100140b00a02e214063800010015308160140340b80c800002002b0602c0280681701900000282a02c0280681701813a00025e052020028160140340bc0000000200180502c0280680c7000020028cd02c0280681701900000000800a0585b00d02e1cdc000000100140b00a01a03039380005202002816014328068178000020028162e20040681701900000400502c0288a01e02e03200000800a6700500d02e15c0640000000200280a01a15c060917
  | 8, 4, 0 => 0x20028160140340b8e201900000400502c0280b8310180560000000100145f00101a05c063800010015338160140340b80c80000200281601467c0680c12300000400502c0355c81705c0320000080e00140b07b0140340640000100140b00a01a05c7000c8000020028160140340bbe201900011d00502c028068170d00320000000100140b00a02e1340638003aa0200281601405c0601580000200b07b0140340b83101900000400502c0d80500d02e03200000523a0583280a01a05c064000010988028160140340b80c8
  | 8, 4, 1 => 0x20029a302c0280b84d01900000400502c2d80500d1ee03200000800a058050170d00300ac0000100140b00a02e1340607380002980400502c0280686401900000406d00a028068170ae03200000800a0580500d30205c0640000102c00b00a01a05c1880c8000020028167c80280680c1230000040054ca0580500d02e03200000800a0580500d02ed6c064000010f8c028160140340b80c8000000040050140340b857018e0000000800a0080080d02e031c0000800a0585b00d02e0b80640000520203c00502c028068178
  | 8, 4, 2 => 0x200280a01a05c2b98901900000400502c02806817018f9600000800a0583d80a03c05c0640000100140b00a01a05c0d80c80000200281601a05c1700c12300000400502c028068171d003200000800a0580511402e0300ac000164020028160020340b80c80000200282a02c0280680c1230000040701600140b00a01a03200000800a0580100d02e0b8064000052020028160020340b80c8000020028160141d006817019000004016014118068170181120000000100580681705c0c40638000100145f01601a05c1700c8
  | 8, 4, 3 => 0x203c005084028068170190000ea80502c028068170d003200000800a058068173440b8064000010014d180a01a05c2b80c800002002816014f980681701900000400502c028cf80d02e0320000081760140b00a01a05c064000310020028160140340609180000200281601412c0b80c02b00000000810c0140b00a01a031c0000800a028068170ae03039c0000100585b00a01a05c1880c80000000407000a0580682e018e0000400502c0040681739803200000800a058ce00a01a048064000010c48028160140340b80c8
  | 8, 4, 4 => 0x140b00a01a05c188680190000040160140340b83101824600000800a0580500d18c0302240000102c0028160140780b80c80000200281601405c060156d500000400502c02806817018e4200000802c0080500d02e0c40640000100140b00a2c80341580c8000020028167c8028068170190000040be02c028068170620320000085f40140b00a01a05c0640000100140b00a01a05c0600680000000000800a0040f017018c0000407000a0585b00a01a03200000800a058050f802e15c0640000100140b00a2680340b80c8
  | 8, 4, 5 => 0x2002a4d02c0340b82e0190000028160140340b8684f20320000083180140b00a01a05c0640000000200281603c05c1700c7000020028162e20280686401900000407000a0580100a01a03200000800a0a80b00a01a05c064000000020380160140341880c700002002816014035f381701900000407000a2f80b00a01a0320000081600140b00a01a05c2240000100140b05901a05c0604480000200281601a05c1700c09d00000400502c0280681771e0320002b50100140b00a01a05c064000052020028160140340b8648
  | 8, 4, 6 => 0x200b00a01a05dce03101900000400502c1ec0501701805600000502c0280691402e1a00640000101c002816014034d100c80006c40400502c0280681701900000400502c2d80501e02e0320000290100140b19c0140340bc0001da020028160140880b80c80000001480800a0580500d122e000c400800a0580500d02e03200000800a0580500d09a03048c0000100140b00a02e134061688000fa00400502c0280681701900000000800a0580500d024031c0000802c028068173440c40640000101c002816014034060918
  | 8, 4, 7 => 0x20028160140780b80c12300000407000a0580500d01813a00000800aad00b00a01a05c0640000100140b00a01a0480607380000203c02a02c0280681701900000400502c0080501e02e03200000800a0580528201a05c0640000100140b00a01a05c060c98000000040160140780b831018e0000400517c0580501e02e03200000502c0280684b02e1a00640000100140b00a03c6080b80c80000200b00a01a05c1880c09d00000400502c0280686602e03200000800a0580681705ccc00640000109b8028160140340b80c8
  | 8, 4, 8 => 0x40051b00340b857018e000040b000a0580501701805600000800a0580500d02e2140640000101c0028160140340b80c80000000400502c00406864018e0005300800a0580501709a03200000800a0580500d02ebe40640000000203800502c0280f00c70000200281601405c0904d01900000400502c02806bea02e03200000800a68c0b00a01a0480640000100140b04601a05c1700c8000020028160140347800c12300005e80800a0580500d02e03200000800afa40b00a01a05c0640000102c0028160144380b80c8
  | 8, 4, 9 => 0x200281601405c060153bb00005300800a028068170ae03200000800a0280681702415c06400031002002816014034ab00c80000140b00a6540340b86801900000400502c028068172820320000000100140b01705c0300ab80000a0580500d02ec003400c8000020028160020340b95c01900000400523a0580500d0182460000290100140b00a01a1900640000000a40400502c028068177000020028160140340b84d01900000000800a0580500d13a031c0000800a0580501e02e6880640000100140b00a3e60340b80c8
  | 8, 4, 10 => 0xd180400502c0280681701900000400502c0280681738e03200000800a0580500d1e005c0640000000200281601405c2400c70000140b07b0140340b86801900007680800a0588800d02e03200000800a2f80b00a06005c064000010015f68160140340b80c80000208000502c0280681701900000400502c02806bec02e03200000800a059f580a01a05c0640000100140b00a03c05c0604e80000200b00a08c0340b83101900000400502c028068176ba03200000800a0585b00a02e0300ac0000104740b0210140340b80c8
  | 8, 4, 11 => 0x20028160020341581701900000400502c02806817018fc200000800a059f780a01a05c0640000100140b00201405c0601580000205800506c0280681701900001480800a68c0b00a01a05e000000010058050170620300ab8000100145f01601405c0601580000213880502c0280681701900000400502ccd40501701805600000800a058ce00a01a7300640000100140b00a01afb80b80c8000020bf00502c0340b82e01900000407000a0580504601a03200000800a0580500d0c8f58064000052020028160140340b8738
  | 8, 4, 12 => 0x2002816014034323d801900000000800a00406817018105c000001520140b00a01a05c2738000000203800502c0280601570000000403700a0580500d018e0000413c00a0580500d01824600000800a058b880a02e1340640003100201c0160140340b80c8000020028160140340b8180190000028160140340b86865203200000800a4740b00a01a05c0640000100140b00a02e0300a89180000203c00502c0282381701900005480800a0580080d02e0320000a90101780b00a01a05c064000000020028420140340b80c7
  | 8, 4, 13 => 0x20029710140340b85701900000400502c0282301e02e03200000000a0580681705c1a00638000100148e8160460340b80c8000000040050020340f017018e0000417e02c0280681706203200000800a028068170ae7040640000100140b00a01a05c0610180000000400502c028068ad018e0000400502c0280b9a201805600000800a058a300d02e0b80640001600140b00a01a05c3400c8000fc40400502c0280681701900000400502c0040681705c0320000001560140b00a01a0480638000100140b00a01a030220918
  | 8, 4, 14 => 0x200b00a0020340b83101900000400502c0340f01705c0320001880100140b05d01a05c06400014c020028160140340900c8000020d687000a0580500d01900000400502c0280b80c09c05600000502c2d80500d02e1a00640000003b4040050020340b80c70000216c07000a0580500d0190000040050140340b85740803200000800afc80b00a01a05c0640000105f83800502c0280680c8000b540400502c0280681701900000400502cd780500d02e03200000800a0580681705cae00640000100140b00d02e0b8060418
  | 8, 4, 15 => 0x40b002c02806817088e0000000800a68c0500d344031c0000502c0080500d02e1a00640000101c0028160140040680c80003b40400502c0340b82e0190000040053700580500d02e03200000002c028068170621a006380000a2f80b00a01a05c3400c8000020028160140340b80c08900000000800a0580081709a031c0000800a0580500d02efcc0640000104f0028160140340b80c80000200281601445c0681701900000400502c0040681733c03200000800a0580500d02e0319940000100580514601a05c1880c8
  | 8, 5, 0 => 0x40050020340b857018e0000400502c0280b9cc09a03200000800a058dd80a01a05c0640000105f8028160140780b80c8000020028160140340bbf501900000007000a0580500d0d0031c000000100140b00a19605c06380000a0580500d02e1a00609180000200291d02c028068170830000000080e00580100a01a031c000290100140b00a02e1340640000100580500d02e0c4060418000020028160140340b80c7e900000400516c0283a00d02e03200000800a0580500d02e03088c0000101c0028160145180680c8
  | 8, 5, 1 => 0x403d00a0580500d018e0000400502c028068170180e600002914c020028160140340bc000152020028160f20340b80c80000a40400502c0280681702500007680802c028068170620320000080e00140b00a01a0780640000100140b00d02e0b84a00c8000020028160141180b80c02b00000400502c028068170182020000290100140500d02e15c0640000100140b0520140340b80c800002002816002034c08170190000028160140340b9a20d003200000802c0280681e02e0c40640000101c002816014034060418
  | 8, 5, 2 => 0x20028160b20280681701900000400502c029fc00d01824600000800a0580681705c0300ac0001da0203800502c0280680c8000020028160140341586401900000423a00a0580500d02e03200000502c028068170d00302740000100140b00a01afdc0b80c80002ac0400502c0340b82e01900000400502c5c40500d0240320000087ec0140b00a01a05c0640000100140b00a28c0780b80c80000000400502c0287c017018e000040050140340b9cc0ae03200000800a0580681705c15c0640000100140b00a0020780b80c8
  | 8, 5, 3 => 0x200b00a01a05c2b83101900000000800a0580504702e031c0000000000c02816014034063000000014668160140340b80c70007540400502c0280680c12300000400502c0280686405c03200000800a1400b00a01a05c06400043c0200280a01a05c2b80c800002002ad202c028068170190000040057f40580500d02e03200000800a02806b8b02e15c0640000100140b00a03c05c0604180000200281600267c068170190001fc80800a0580500d02e0320000a90100140b00a01a1900640000000140b00a03c05c3400c7
  | 8, 5, 4 => 0x20028160140785d0170190000558080e00140b00a01a03200000800a0580500d02e031cdc0000100dc028160140340900c80000203800502c0280685701900007680800a0580501e02e03200000800a0a80b00101a05c0640000104f00282c0140340b80c80000200b00a01a05c1880c02b00015180800a0580501709a03200000800a0580500d06203048c0000105f80281601405c0601580000140b00a01a4840b86801900005580802c0280681706203200000800a6100b00d02e0b80640000100140b00a01a05c2400c8
  | 8, 5, 5 => 0x20028160140340b80c7f700000400502c028a30170180560000000100140b00a0c8134063800052020028160140340900c8000020028160140340ba7001900000400502c0280081701805600000800a0580500d0d003048c000310020028160020340b80c8000020028161940340b82e01900000407000a0580500d0180560002810100140b00a01a05c0640000100140b00a7f00340b80c80000140b00a08c0340b86801900001480800a058b880a01a05e0000000100140b00101a0480638000100156f0160140340b80c8
  | 8, 5, 6 => 0x200281601405c0604102b00000400502c8500501709a0320003fd0100140b00a01a05c0640000100140b00a02e5702680c80007680400502c0280b80c02b00000000800a0580502202e031c0000000a058050170d00300ab8000100140b00a01a191f100c80002a40400509e0280681701900000400502c028069140182460001d50100140b00a01a05c0640000100148e8160140348f80c800002002bfc02c0280681701900000418402c0280681706203200000800a0580500d02eed80640000100140b1290140340b80c8
  | 8, 5, 7 => 0x203c00502c0340b82e0190000043fe00a0580500d02e0320000000100140b00a114048063800010058050ca01a05c1880c80000200281601405c2687a01900000407000a0580500d0180ca00000800a0580500d02e0c4064000152020028160141980b80c80002ac0400502c0280f01701900000000800a028068640ae031c0028e0100140b00a01a05c0640000100140b00a03c05c2b80c80000140b07b0140340b80c09d00000400502c028068641c403200000800a0580500d09603048c0000101c00298402c0280680c8
  | 8, 5, 8 => 0x3b40400502c0280b80c02b00000400502c028068177fe03200000800a0589480a08c03406400014c020150160140340b80c8000020028160140340b86801900000407000a058050ca01a032000000052020028160020340bb8000004300400502c0280b80c7000020028160020340b84d0190000bf00502c028068170d003200000800a0580500d02e9e40640000100140500d02e5702b80c8000020bf0160040280681701900000407000a0580080d02e03200000800a0580501e02e0300ac00800a0580100a1940340b80c9
  | 8, 5, 9 => 0x140b00a28c0340b86801900000407802c0280681706203200000800a0580500d09605c064000010434028160140340b80c80000140b00a0020340b86801900001480800a0580500d02e73200000800a0580519f01a190064000460020028160140340b80c8000020028160140360001701900000400502c028068cb02e03200000800a4e40b0020140340640001520200281601405c2680c80000200298402c0280f01701900000400502c0281581709a03200000800a0580500d22805c0640000100140b02c0140340b80c8
  | 8, 5, 10 => 0x20028160140340bb9101900000400502c0280b85701805600000502c028068170d003020c0000100140b00a1940780b80c80002a4040050140340b8570190000040780e00140b00a01a03200000800a0580500d18c05c0640000100140b00a02e1350980c80000200280a01a0ac0b85701900000400502c1ec0500d01824600000800a0580080d1e005c064000804020028160140340b80c80010040400502c0280681701900000413c00a0581980d02e03200000800a0580501709a0b80640000100140b00a01a4843400c8
  | 8, 5, 11 => 0x800a4740b00101a05c0640001560200281601405c0601580000000400502c028068e2018e0000400502c02806817018daa00000800a058050f801a05c064000000020028162200340b80c7
  | 9, 0, 0 => 0x100140b00a0020340b80c80105f8028160140340b80c80000200281601405c0601570100140b00a08c0340b80c8000020028160140780b80c70100140b00a01a05c0604e80100140b00a01a05cd100c80000203800502c0280680c70100140b00a01a05c0609180100140b0020140340b80c80000200b00a01a05c1880c70100145f0160140340b80c80100140b0b60140340b80c80000200281601a05c1700c70102c0028160140340b80c80100140b07b0140340b80c8
  | 9, 0, 1 => 0x100140b00a01a05c060738000020028160140340b80c70100140b19c0140340b80c8000020028160140340609170100140b00a01a05c3200c80101e0028160140340b80c80100140b00a1940340b80c8010014c20160140340b80c80100140b00a01a05c060158156020028160140340b80c80100140b00a01a05c2b80c81da020028160140340b80c80100140b00a01a0780b80c80100140b00a01a05c0604180000140b00a01a05c3400c70100140b00a28c0340b80c8
  | 9, 0, 2 => 0x100140b00a33e0340b80c80000200280a01a05c2b80c70000200281601405c2680c70100140b00a01a05ccf00c80100140b00a01a05c1700c8152020028160140340b80c80100140b00a01a0ac0b80c80100140b00a01a05cae00c8000020028160140343200c70100140b00a01a05ce600c8052020028160140340b80c8000020028160020340b80c70100140b1710140340b80c814c020028160140340b80c80100140b00a01a05c0900c8010014d18160140340b80c8
  | 9, 0, 3 => 0x100140b00a01a12c0b80c80100140b00a01a4500b80c80100140b00a01a05c3400c80100140b00a01a05c1880c83aa020028160140340b80c80100140b00a01a05c0604480104f0028160140340b80c80100148e8160140340b80c80100140b00a01a3c00b80c80000a40400502c0280681770100140b00a01a05c2680c80101c0028160140340b80c8310020028160140340b80c8000020028160140340900c7010014150160140340b80c8
  | 10, 0, 0 => 0x20028160140340b80c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 59
  | 5 => 70
  | 6 => 81
  | 7 => 92
  | 8 => 103
  | 9 => 92
  | 10 => 81
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 11 0) :: stateWires n (ids >>> 11)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ffff8000000000000003800000001f00000000000000001ffffe0003ffffc001fe0e000000007c0000000000000000000000000fffffcdf8000000ff0000001fe000000ff38001e0001c00000003f81f98e73003cf07dd00000000000
  | 0, 1 => 0xfffff000001c000ff000e00000001fc0fcc739801e783eebc3c33c55e7fffffffffffff800000000001c00000000f80ff000cd8001c1f0f0fc0e07801fe1fccfcc000000000000000000000007fffc000000007fffffffc00
  | 0, 2 => 0x666596e77ccccacdfe55fe00ff000ff81fe001ff0ffc739801e783ee8000000000000000000000007f80066c0001c00000000f80fffff0000000000000000001999959bf0000000000000003fc000001e60000000000000000007e03c3
  | 0, 3 => 0xfffffffffffff000003207fe3800000001f01e0001e20f3c7000000003e03fc003fe1ff8e73003cf07dd7ffffe6fc00ffff807ffffff00ffffff8063800000001f01e1e19e2af3c7000000003e03ffffff7fe78fffc3fffc7fffffff80fc0c
  | 0, 4 => 0x1c00000000f80ff000f1079e01c000f00007001fe1f8cf0c700001e783e03c3c33c41e7f0003fc0038007f8000003fce0f8787e0703c00000fe07e639cc000001f01e1e19e2af3c0001ffffe0003fc000001fe0e000000007c07f8007ec3cf
  | 0, 5 => 0xff000cd80003e0f0f03f1f87fe01e033030739801e783eebffffff7fe78e003fc0007c07f8007883ff00000079e0000f0f0c0007980000000000001ffffe0000000000000000003fffffffffff0003c0003800007f87f33f3
  | 0, 6 => 0x7ffff8000fffffcdfff9fe00ff000ff81fe000000ff07000000003e03fc003c41e7f0703c3c0381c007807f23f300e0787e0003800ff0f047e60000fffffdcee00000000003fffe00001fffc00003ffe018e70003c007dc7878078a3cf
  | 0, 7 => 0xe3ffffffff07f00fff027861fe00ff000ff80000000000000001fffffb9dfffffc001fe00000000000007fe6566fc00e000787e0700000ff0fe07e60000fcff2dcee01fe0000fc383e1fffffc0f000000000000000003cf00007ffff8003cc
  | 0, 8 => 0xe00079e0038f0f0cf0479e0000f0fc0000001fe0000fc383e1e1f81c0f003fc0001f800003ffffc0000000000000000007f8000000fffff0007f9c000ff000e001fe001fc0ffffc01fe001ff00000000000000003fc0000007fe6566fffc
  | 0, 9 => 0xff007f8007fc0ff000ff8001ffff000000000000000000038c67fe187c1143c3cc3aa1800003c3ff0000787fe0003fc00e000780003800f00f04787fe00ff000ff81fe0019b00000001ffffe0003ffffc001fe71ffffffff83f87fff877c30
  | 0, 10 => 0xff807ff803f00fff0078000000fffc00001fffe0000ff38c67fe187c117fffffffffff0003c0003800000007f00001c00000000f80f0000f10001f800f0000ff01e0001fe0ffffffffe001ff00000000000000003ffcf00007ff860003fc
  | 0, 11 => 0x1c007f8006fc0ff000fd87fe0000fffff0001ffffe00000383e001e0000e003fc3f99e180003332cb73bfffffe6ff2a0000000000000fffff0007983800000001f01fe00000000383e1fffffc0f003fc3f99f98e000000007c0780007e83cf
  | 0, 12 => 0x6e7700000cdf80439cc00f3c1f75e1e19e2a003fffe000000003fc003fe0007fffcccd348c41999a9900d51c19800618f85f00f3f12f9e3800000001f01e1811e2af3ffffe000003e0000000000000000000000000000007803c3
  | 0, 13 => 0xe00079e0e3af0f0cf1579e39cc00f3c1f7401e01e08f0c03ffffffe00ffffffc01ffe718cc03cf07dd078798757cffffffffffffff333353207fe39cc000001f75e0001e2af3f83e1e0001c0f000003f99f980003ffffffff800000003ff
  | 0, 14 => 0x1c00000000f80f0000ff07fe0000cc000dc81999959bfcabfffe00000000003fc3f98007f803fc003fe0000007f03f3e0f8787e0703c0000000000000000000000000000000000000018190180d33332b37f9100003fffff73bfffffe6fffe
  | 0, 15 => 0x1ce60079e0fba0000030079e01c0f0fc0c07801fe1f8cfcffffe00001fffc03fffffe018ffc03ff007fe7fff800f00cff00000000000ff000ff8001c600ff000e0801e0001d00c383e1e1f81c0f003fc3f9800707c3fffff81e7ffffff33ff
  | 1, 0 => 0x7ffffee77ff000cd87fdfffffffff2311ffffe640ff4739801e783eeb03023055857f80003ffc01fff8007fc000e0007f800700000000fe07fe0000000001c01999959bfc2b8001e0001c00000003f81f9ffffc03cf07dd00000000000
  | 1, 1 => 0x78000000000000f007e7c1f0f0fc0e079fffffffffcc000000000000003fc3318000e000000007c07e0007ec3cf00007ffffffffffffffffffe39cc00f3c1f75f9f9dfbff3f83e1e1f81c0f000000001f87f800000007c07f8007fc3cf
  | 1, 2 => 0x1ce0007800fb8f0000f1079fc000f0c00e06001801fc8fcf83e001e0000e003fc3f98000f8003c0007e07f80000c00cffff800000000ff0000000000000cccb2dcee00000000000000199965b9dc000000000071ffffffff83f807ff803c00
  | 1, 3 => 0xff007f8007fc0ffffffffffe01c000f00007001fe1fccfcc000199965b9df3332b37e00707c3c3f0381e007807f23f31c000079e0fb2f0f0cf1579e3800000001f01e1e19e20f3c0000000000003fffffffe0000003ffffffff807ff803fff
  | 1, 4 => 0x7ffff800000ff00007e1fffffffff0001ffffffffff07399fe1863ee83c3cfc5419f0703c3c0381c000007f03f300007f8000000fffff000000380000c001f61e1801e28f3c000199965b9df33328001940f83f0f2370da19e62e63326
  | 1, 5 => 0x7f8000000ff0000007f9ffff00000fffe0000064000ffffe00000462000000c8000f0703c0003800007807f23f3ffffe66596e77ffffffffe543800000001f01f9995fbff3fffffffffffffffffffffe00007ff30d377246619ae6c32a
  | 1, 6 => 0x660006e4000000000001ffffffffffffe01fe1fccfcc739801e783eebfffffc55e780003332cb73b8000066032200007ffff800000000fff807fffff0000e001fffffffffcf800000000000000003f80007fffffffffffffffff8003fc
  | 1, 7 => 0xffffff8007fc0ffffffff801fff0fffc0fff9fffe1ffcffc000199965b9dfffffffffff8070003cf001c007807823c31c007ffff8f80ffffff107fe0000000000001e0000000f300001fe001b903fc003361ff0f83fc3f0381e7f80780cff3
  | 1, 8 => 0x666596e77c0000c106140000fffffdcef999959bfca8038001e0000e003fc3c11e180703c3c0001c007807823f3fffffffffffff00000fffffe3800000001f0180001820c2800018000180033332b37f917fffffff03ffe00000000000
  | 1, 9 => 0x1ce0007800fb8000000000003800000001f01fe001ff0f3ffffe000000003ffffc000000000000000000000007f03f31ce60079e0fbaf0000f1079fc1f000000000001fe1fcc003ffffe1f81c0f0000000000000003ff2cb73bfffffe6fffe
  | 1, 10 => 0xfffffc15001c1f0f0fc0e07801fe1fccfcffc7ffe1ffff1ffc3fc3ee1e0e73003cf07dd7878678abcf00007ffffee77ffccacdfffc39cc00f001f71e1e19e2af3c03fe01ffe00fffc003fe1fff07c03c0fc7e1807f87f300c
  | 1, 11 => 0xe007f801ff0030000ffe1fe60000fffff0001fe0000000000000000000003c0003c01e78e000000007c07ffffffffff00e0007800038f0f00f0479e000000000000001fe198c0000001ffffe00033332b37e00707ffc3fff81f807ffff3ff3
  | 1, 12 => 0x7ffffee7700ff0cc67e400003334d2311999959bf357ffffffffffffffffff37e000e730000000007fffff8a800fffffffffffffff0000007f9ffff0000000006666a6400000001ffffffffffffffffe0000003ffffc00066665000328
  | 1, 13 => 0xe0f87fffffe7f000000000000000000000001fffff9b0003fffffe001ff03ffffffffff8e003c00007c0780007883ff1c00000000f80f0000000799c1f0f0fc0e07800001fc00007c7e1e1fe3f1ffc3fc06e067f80000003fe0000007fc003
  | 1, 14 => 0x666596e7700cc0cc664439cc00f3c1f75fffffe2af3c7000000003e03c0003c41e78e000000007c07878678abcf1c00000000f80ffffff1079ffe00000001f01fe001ff0003fc01fe001ff03fc003fe1fffffffffffffffe666566ff2a
  | 1, 15 => 0xe0007fffff00000000fe07e63800000001f0000001e00f0ffffe00000000000003f80000e73003cf07dd787fe7ebbcffffffffff800000000fffff9c000f0000e00000000000fc0000199965b9dff332b37ff70e7fc03ffc7dff87fff8bfcf
  | 2, 0 => 0xffffff8000000ffffffffff9c63300f3ce08be1e181d5f3383e1e1f81c0f003fc3319f90e730000007c000000000000e0e000780003800f00fe4787f800f0000ff0000001fc0fcc038001e0000e000000000007ffffffffc0007ffff8003fc
  | 2, 1 => 0x1ce6000000f80f0f0cf1500039cc00f3c1f75e1e18000f3383e1fffffc0f3ffffc001fe0e73003cf07dd7ffffffffffffff800001188ffffffffffe39cc00f3c1f75e1e1982af38000000000000330003360007f803fc003fe0000007f0000
  | 2, 2 => 0xfffffffffffff00000fe07e7c000f0000e000000000000000001e1f8180d003fc3319f90e730000000007878678a800e3ffffffff07fffffffffffe3800000001f01fe001e20ffffffe6669a46200000000000707c3c0003800007f87f33f3
  | 2, 3 => 0x666596e77cc000cd8655ffff3334d2311fffffffffffffffffffffffffc003fe1fffffffffffffff800007fffff1f07f87e00fc300ff0019fe0000000000ffffffffe00000ffc01fffffffdc000000000000003332cb73b9999a9900d5
  | 2, 4 => 0xe000787e0703c00000fe07e7c000f0c80e06800001fc0fcf8001f9965f9df3332bffffd800030000300000000660322e31fff87ff0470f0ff0eb8600000fccb2dcef999959bffe80001fffffffff3332b37ffffe0f3c03f3fc37807e07983c
  | 2, 5 => 0x79e0e32f0f0cc1579c39ccfffffdffe0000000000003fe01ffe00fc03ffc01fff8e73003cf07dd000000000000000000000000ccffacdf8000000cccb20001999959bfca00001f9fe5b9df33feb37ffd7fffc000000007ff867fe800
  | 2, 6 => 0x1ce60079e0fbafff0cfdd79fc000fffffe00000000000003f000000003e03c0003fc1e7f0003c320381a006607f33f31ce60079e0fbaf0f0cc15000000000fff007ffffffffffff8001e1f81c00000003f81f98e700000007c07878078a3cf
  | 2, 7 => 0xf00787ffffffffffffffe001ff00038c67fe187c117ffffffffff8e733ffffc7dd7fffff8abff03e187f8180790ff03f0cf860000cccb2dcef8181182ac280001ff965b9dfff32b37fff7fffc00003fff800007ffc03
  | 2, 8 => 0x666596e77ccccafdffd7fffffffffffffe1e19e2af3c7000018603ecbc3023c55e78f83c3c0fc7e1807f87f33f300007ffff8000000000007e039cc00f3c1f741e1e61d50c003ffffffffffc03ffc01fffff803fc003fe07f800000000
  | 2, 9 => 0x7ffffee77f0f0cc1579dc000ff000fc81fe001ff0fff8c67fe187c117c3c33c55e7f18cccf1c4f1961e1ce1ab1a1c00007800f80f0f00f1079e0000000000001fe001ff0fff8001e1f81c0d003fc3f99f9ff803fc003fe0007ff803c00
  | 2, 10 => 0xff00007ffffc000fffff8006000000c301c65999959bfc287c1e1e07e3f0fffffc07e0671ffffffff83f800000000001c00666596ff7fcccafdffde0000000001c0180001820c287399fe187c117c3c33c54187fffc03ffffff800007ffc03
  | 2, 11 => 0xe319ff861f045fffffcff861c1f0f0fc0e079fe01e0330300ffe1fffe01fc3fffc03e0000003332c800066665000328e3e67ff9e707a0ff0c0ed061fffffffff000000000000003800000000000000003f81e1ffffffffffffff80007883cf
  | 2, 12 => 0xffff800000f80fffffffff9fffff00000000000000000fff8c67fe187c11400000080180000333efb73bfe7e766ffee00007fe590000ffcca0007f839cc00f3c1f75ffffe0000000001fe001b903fffff37fff7f803fc003fe07f80066c3fe
  | 2, 13 => 0xffff8007fc000fff007ffe01ffff000007ffe00000fff0000199f7c0003f3f38001f6707c03c0ff81e7f807ff300f1fff807ff8ffffffff01f819c633fffffe0fe1e1e61d50c0738001e003ee003c03c11e1f18cffc30f82280000000000
  | 2, 14 => 0x7fe596e77ff0000007f9c7fffffffe0fe01ffe1df0c0000001e780003ffffc0000000003fff000007ffff8003fce0007fffff000ffffffe07fe0000f0000000000000000fc3f3f9e1ff9fefbc3ff3fddff80000000000007ffffe63000
  | 2, 15 => 0xe000780007000f0000fe07fffe00fffffff81fffffff0ffffffe00001ffffffffc001fe00000000000007878660a800e0f878000700000000fe07e601ff00fff007ffffffffffff8001e1e01c00003c03f81f9ff803ffffffe000000000000
  | 3, 0 => 0x7ffff8000fff0c0007f8000000f3c0001f9f9d9bff33ffff99964462333328c8194fff33ffcf3ffd7ff867febffe0f8787e0703c00ff0cc60003800000000001e0001e20000000000000000000003c01e18e730000007c0780007883cf
  | 3, 1 => 0x79e0e32fffffcdff9c3fcf00f3c1f75ffe1fe3bf3c7000018603e03c3023c41e78e733fffff7ffffffffeffff1ce60079e0fbaf0f0cf1079fffffcccb2dcee00000000000000001ffe000003ffc000007fffc03cf07dd7ffffffffcf
  | 3, 2 => 0xe0f800000703c00ff0fe67e639cc00f3c1f75999959bf000700198001bf03f0003f61f7f18cffc30f822860610654201ce0007980fbaf0f08f1579e0000fffff000000000000ff38c67fe187c1143fffc3be180e73003cf07dd78786000000
  | 3, 3 => 0x1ce6667df6ffffcfcefdffde000000c301c658181182ac280001fffffb9dffffff37ffe707c3f3fcbf3fe67fd7ffffb000067e5feff7ccccacdfe5dfffffffff0001ffffe640ff0000181901b9dc0330337f917fffc000000007fffffffc03
  | 3, 4 => 0x1ce60079e0fbaf0000000799fe00ff000ff81e0001e20f3c000001861b9df0302337f850e73003cf07dd7ffffffffcfff007fe597ff7ffccafffffe0000cc000dc81980019b0ca80001ff965ffdf3332b37ffff07c3c3f03800007f87f33f3
  | 3, 5 => 0xffffff8007fc0ff000ff87fe380c0003c1f05e0019e22f3ffc01fffffffdfffffffffffffffc000007dd000007ffc03ffff9982091880303132002239cc00f3c1f75e1e19e2affc00000000000033332b37e000e73003cf07dd0000078a803
  | 3, 6 => 0xff07ff8007fc0ff00fff9fffc1f0ffffffcffffffffffffc7001fe0003e03fc000001fe00000300c8721e666566fc081f07ff87fffc7ff00f0198780000ccfbedcef999959bfca87c1e1e07e3f0fffffffffffffffffffffffff878678a800
  | 3, 7 => 0xe319ffe79fe77cfcfbcffe740000cc082c08a181841950838fe7fff87c1f403fc3f99f9f0003c0003800007f87f03f3ff007f8000000ff000ff87f9c633ff0c3e08a1e1e61d5fff83e000000000003fc3f99e1fff3003cf07dd7ff867febcf
  | 3, 8 => 0x1ce6000000fba00000f1500601ff00fff007e01ffffff00c7c1e1e07e3f0ffc03c0660000003f3fcb73be666566ff2a00007e7f96e7700000000001c633ff0c3e08b9f9f79ff0c003e001f8000f003fc001800707c3c3ff381e787fe7f33ff
  | 3, 9 => 0x1c060001e0f82f000c011019c1f0f0fc0e07801fe1fccfc073fe01ffe3effffffffffff800030320301a00660663322ffffffffffffffffff000001fe0fff000ff87fe001ff3ffff3e1e1f81fef3c3fc3fd9ffffffc03cf3ffff87867fffcf
  | 3, 10 => 0xe319ff861f0450f0f3fff8660000fffff007fffffe000ff3ffffe1f81c0f3fffffffff980003fffff73be67fd66fffa1fff807ff8fff00fff01f8000000ffcf3dcef9f9f79bfcebfffffffffc0f000000000000ff3c3fcfc7fdfff87f8efcf
  | 3, 11 => 0x1cfe007fe0fbef0ffcf1779e39ccccfbedfff999959bfca800000186038c800000000000f83fffffc7e1ff80780cc0cffff8079e0fbaf0f0cf1579fffff00f3c1f75ffffffff000739801e783eeb030230540070003c0003800006607f33f3
  | 3, 12 => 0xe0f8787e0003800ff0fe67e7fffff0fc0fffe01fe1ffffcf83e000001c0f000003f9801fffffffffffff80000000000fffffffffffff00ff00007e1fe00ff000ff81fe001e20ffffffffe001fffffc003fffffffffc000000007ffffffc000
  | 3, 13 => 0x666596e77ccffafffff63e0f0300d03006600a0000100001999640003ffffc001947ffffffffffff807807823c30000666596e770c0c20ca8400000cccb2dcefffffffffca800019f97fb9dfff33f37f977fffc000008c47fffffffc01
  | 3, 14 => 0x1ce60079e0fba00000000001fe33ff0c3ff8bfe001ff0ffc0001ffffffffffffffffffff07c3c3f0381e7ffffffffff000000000000000ff0fe67e7ffff000000001fffff9bf0000001fff7db9dffff3b37fff707c0000000007ffffff3000
  | 3, 15 => 0xccccacdfe540000fffff0001fffe0000ff38061fe187c0103c3cc388180070003cf001c787860003cce0f8607c0603c00ff0fe67c63fff0f37f1f97fe67e033030038001e783ee803c03c11e7ffffc00003fe0000007ffc03
  | 4, 0 => 0xffff981a01008333353201a239cc00f3c1f75e1e01e28f3ff001f8001ff03f0003fe1ff8073003cf001d00786002800e0fff87fff03f00ff0fe67e60000000000001ffffffff0000001fffffb903fffff37fff0f83c3c0fc7e1ff80780000c
  | 4, 1 => 0x1ce60079e0fbaf0000f10000000000000000001ffe00f000738001e783ee3c3c33c51e7f18cffc30f82280078071030e0007f8007fc000000fe07ffc633ff0c3e08bffffe1d50c00001ffffffffffffff37ffff18cccc10480001818810010
  | 4, 2 => 0xffff998001180333353201aa0000ffffffffe00001fffffc000001ffe00fc000000000071fcffff0f83e87ff9ff77f3e018780607004000f00e20600000ccfffdcef99fff9bfca8739801e783eebc3c33c55e18e73003cf07dd7fffff8abff
  | 4, 3 => 0x79e0000f0f0cf0079fffff00fff007fffffffff00003fe00000000003ffc01e000e73003cf07dd787fe7fbbffe0f8787f9703f00ffafe7fe60000cccb2dcee000019bf0080001f9ffdb9dff3ffb37fff7fffcccd348c4198001900d5
  | 4, 4 => 0xfcfe0079e0fbaf0ffcff779e380c0f03f1f05fe01e022030000199f7db9dffffff37ff7007c003ffc01e007ff803000ffff800001188333353201aa06030f00300821e006011003f399e1e79feebc3c33fd5ff8e73003cf07dd787867fffcf
  | 4, 5 => 0x7ffffee77fffffffffffffccfff3cfff5fe001ff0ffc0001ff9640003ffffc001fe00003ffffffff800000003fc0000787e00000ccffacdffe039cc00f3c1f7581e11e2af2f83e0000000003fffffffe0000003c3f00000007f87803f3
  | 4, 6 => 0xffffffffffe39cc00f3c1f75ffe19ffaffc03fe01ffe00ffffffc07e060e73003cf001c7878678abcf0000666596e77ccfffcdfe55fff0fffc0fff80000000000383e1e1ff9c0f003fc3f99f9ffffc00003fffffffffffc03
  | 4, 7 => 0x333353201abffffffcb2ffee000000000000001ffffe0003ffffc001947fffc00000000000000000001fe78079e0ffbf0f0cf1df9e0000fffffffffffffe000fff83e1e0001c00003fc3f980000003332cb73bfe7e766ff2a
  | 4, 8 => 0xe0f800000703c00ff0fe6007c030f00c0e008001e1fc4fcc73fe01ffe3effc3c33c55e78e733c3ff07dd787fe78abffffff80000000000000fff801c1f3f0fc3e07a01fe7fcdfcc739801ffe3effc3c33c55e780003f3fc8000667fd0003f8
  | 4, 9 => 0xff007f8007000ff000ff87ffc63300000e08a000001d5003fc1ffe07fff0ffc03ffe7ff8000333ecb73be67e566ffea1ce60079e0fbaf000c0110180000cccb2dcefff995ffffffff99fe001ff03ffc33ff5ff80003ffffc000787fe0003fc
  | 4, 10 => 0xfff87ffe07ffc00ff0fe67e639cc00f3c1f75e1e19e2ac280381e1f8000e003fc0001f87fffc00d348c40019a9900011ce60079e0fbaf0c08f1579e39cc00f3c1f7401e00000f000001ffffe0003ffffc001f80e730000000007fffffefc00
  | 4, 11 => 0x7ffff8000fffff000799fe00ff000ff81ffffffffffc73fe01e783eebc3fffc5fe7fffffffffffff807ff803c00e3007f861f0400f0f30e806001fc00ffc007c01ff800e000000199965b9dff3f3bf7ff7ff803c0003fc07f8007fc3ff
  | 4, 12 => 0xfff87f8007fc0ffff0ffe7fe0000cc082c08b999959bf083fc67fe187ff17fc3cffebff80003ffffc000007f80000000000666596e77fffffcdfffdfe00ff000ff81fffffff0ffffc01fe001ff03ff32bfffff80003ff3cff3be666566ff3a
  | 4, 13 => 0x7ffffe034fffffcdfffdfe00000000001fffffff0003ffff99f7dbffc000000000000003c3f0301a7ffffe6fff21ce67ff9e0fbafff0cf157fe0000fffffdceff9f9d9bffb8739801e783ee800003c55e7800000000000007879875430
  | 4, 14 => 0x6e77ccccacdf805c1f0f0fc0e07801fe1fc0fcc739801e783e03c3c33c55e7ffffcccd348c4181821800c5e0e0787c0703c00fc0fe67e60000fffffdceffffff82affb8c67fffffc117ffffc3abfe00003fc30c00007879800030
  | 4, 15 => 0x1ce60079e0fbaf0ffff17f9e39cc00f3c1f7401e1800a000739801e783ee803c03c10000e00003cf07dd780007883cfe0f87ffe1f07d00ff0fe67e63e000f0321f87fe0140330300001fe001ff0000000001ff8000333ef80007ffff8003ec
  | 5, 0 => 0x667df6fffccccacdffde000000000000000000000ffc739801e783ee800000001e780003332cb73b80665003c00e0f878640703400ff0fe67e7ffffffffffffe01fe1fcc003fffe01e0000e3ffffffffe180003ffffc0007ffff8003fc
  | 5, 1 => 0x1f000781f8fc0ff00f018019fffff0fc0e079ffffffff0007c1e1e07e3f0ffc000060060e733ffffc7dd00000000000ffff800007fff00000ff80060000cccb2dcef99995fffcac73fe01e783effc3c33c5fe7f07c3c3f0381e007f87f33f3
  | 5, 2 => 0xff00000000000ffffffff8003e0f000001f8600000033000000000001b9dc000000000000003332cb73bfffff800000ffffffffffffff0f0c000799c000f0fc0e00001fe0000fc3fffffe187fffc00003ffe19fffc3fff03ffe7f8007fc3ff
  | 5, 3 => 0xe0f8787fff03f00ff0fe67e7c633ff0c3e08a000001d50c3ffffffffffffc00000000007fffc000000007878678a800e319ff861f0450f0f30000600000000000000000019bf003fffe6669a0000cccd4c806a0fffc3c0fc7ffff80780fc0c
  | 5, 4 => 0xff007f8007fc0000000007e1c633ff0c3e08a7e7ee7d53d7ff81ffe01ffe3ffc03ff1ff80003fffff81e7ffff8003ffffffff861f045ffffffff861c6330000000001e1e61d50038c67fe187c1143c0003a0187f803fc003fe0780007f83ff
  | 5, 5 => 0xff000000001c1f0f0fc0e07801fe1fccfcc73fe01ffe3efc0000000000707ffc3f0381e007ffff3ff300007ffffee77fffffcdfe54000000000000001fe00000000001fffffc117ffffc001fe0e7fc03ffc7df807ff803c00
  | 5, 6 => 0xff8079e003a00fff007800000000cb2006f999959bf0000001ffffe0003ffffffffff80000000000007ffff8003fc00007e7f96e77fffffcdfff4380000c301f658181182ac2b8c67fe187c1140c0c4080180e73003cf07dd7878678abcf
  | 5, 7 => 0xe0fff87e0703f00ff0fe7fe63e0f0003c1f05fe01e0330300001ffffffffffc03c067fff1803fc20b82287861075430e0f8787fff03c00ffffe67e60000ccfbedcee000000000007c1f9f97fbfdfff33f37f9700000300c8721e600500cc08
  | 5, 8 => 0x1ce6000000000fcfcefdf8000000ffff2dcefffff59bfff80001ffffe0003ffffc067fe00003ffffc0007ffff803ffcff00660006fc0ff000ff87de39cc00f3c1f75e1ff9e2af3f83e1e1f81c0f003ffff9ff980003ff2cb73be666566ff2a
  | 5, 9 => 0xe0e0787e0703800ff0fe47e60000fffff0001ff994000ff07c1e1e0003f03fc03c066067fffffc30ffff87879fffc33e0f87fffff03c00ff0fe67fe0000fffffdcee00000000ff8739801ffe3eebc3fffc55e7fffffffffc8c47ffff8003fc
  | 5, 10 => 0x781f8fc30000000001839ccfffff1f75ffffe000ff3fffe01e780003ffffffffe67f803ffffffe07f8007fc3ff1c000079e0f80f0f0c000799fe00ffc80ffe9ff981ffcffff001fe001fe03fc003fc1fff07f3c3ff381f007fe7f3bf3
  | 5, 11 => 0xffff800007fff00000fffffffe00fffc0ff81fffe1ff0ffc7c1e1e07e3f0ffc03c067fffffffffffffff8000000003000007ffff8000fffff0007ffffff000002310000000000000001e1ff80003ffffc001fe7fffffffffffffffffe6fffe
  | 5, 12 => 0x1f07800000fc3ff00f0198180000fffff1c65fffff9bfff80000000000003f3f3b37e00000003c0fc0007ffff80000cff007fe187ff2ffc08ffd7fe0000ff0000001fe001e00ffc0000000000003ffffffffe7f0003c0003800007f87f33f3
  | 5, 13 => 0x1f060781e0fc2ff00c0190180000ffffffffe00000000ffc7c1e1e07e3f0ffc03fffe0780003332cb73b8000000032ae319ff80070400f0f30ea861c600ff000e081fe001ff0ffc739801e783eebf3f3bf7ff78e73003cf07dd6000060830a
  | 5, 14 => 0xffff800000000ffffffe600001fffffffe0fe01ffe00f0c3ffffffffe4620000000000071ffffcf3f826879fb87543000007ffffffff000000007e60000fffffdcef999959bfff80066001860014003cc00a007f803fc003fe07f8007fc3cf
  | 5, 15 => 0x7ffffffff00000000001ffff00000fffe00001fcc00ffffffffffffff03023055850e73003cf07dd000007803c3ff00660006e40ff000ff86543e0ffffff1f87ffffe033ff000001e07e0003fc03c000067fffc3c0fffffff807fffc0f
  | 6, 0 => 0x1ce60079e0fbaf3f3df357bffe00ffffffffffe001ff0fff83e1fff81c0f003fc3f99f9ffffcccd348c4001981900d100007e7f97e7fccccacdfff7ffcc000000001ffe19ffa00003fe0000000fc0000001e007ffffffffffff800000003ff
  | 6, 1 => 0xff007f8007fc0ff000fe07fe39cc00f3c1f75ffe1fe3bf3fffff99965ffff3332bfff958e730030c07d97878678abcf00ff807ff803f000000000000000fffffdceffffff9bf00000006669a4620000000006a8e00003cf07c0780007883cf
  | 6, 2 => 0xffff800000000ffccafff8000000ffffffffe000000000000001fffffb9dffffff361ff0e73003cf07dd00600602302ffff800000000ffffff150000000000000001ffffffff003fc01fe001ff03fc003fffffffffc000000007fffffffc00
  | 6, 3 => 0x666596e77cfcfbcffe740000cccb2dcef99ff59bfca8001e0007e000c0003c006007ffffc3f0381e007f87f33f31ce60079e0fbaf0f0cf0479e380000c301f65e0001e20f3ffc01fe001ff03fc003fe1ffffffc00000000667fd7ffc00
  | 6, 4 => 0x666597fffccccacdfe57ffff000000001e1ff9fee000000199965b9df3332b37f950e73003cf07dd7ff8678abcfffff999a69188000003201aa0000ffffffffe00000000ffc0001fffffffff3332b37f957f8cffc003fe2ff8007fd7ff
  | 6, 5 => 0xffff8180691883300532000a0000fffff006fffffe00fff3fc01ff965ffdffc003fe1ff8000000000000006606630001ce6007df0fbff0fcef17f9e39ccfffffffffe1e19e2affc000001e783ee800000001e7ffffc000000007fff87ff000
  | 6, 6 => 0xff007f8007fc0ff00fff9fffffff3334d23106666a640003f3f9e1ff9fef803fc3f99f9f1803fc00382000000000000ffffffffffffffff0cffd7fe39cc00000000000000000003fffe1e07e3f0ffffffffe060f83c000000007f80780cc00
  | 6, 7 => 0xfffff87fe7fbe00000000000000000000000199ff59bf0000001fe000000000000000007fffc000000007fffffffc0ce0f8787e0703c00ff0f047e601c0fffff0071fffffe08fffffffffe79ffe80000000000707c3c3f0381e007f87f33ff
  | 6, 8 => 0x6180e32ccccacdf801ffff00000ffffffffffffffffffe006180620cccd4c806280003332cb73bffe6566ff2a00ff807ff803f00fff000001fe00fff3cff81ffe19ff0ffc0001ffe780003ffffc001fe70003f0003f20660007fc3fb
  | 6, 9 => 0xff007f8007fc0ff000ff8655fe3fff0c3ff8e1e1e61f70c3fc01fffffff03ffffc001fe00000000000007fe6566fc00e319ff861f045ff0ff0fb879ffff00000231000001fff00c73fe01efa3eebc3cf7c55e7fffffffffffe000000000000
  | 6, 10 => 0xe0f8787e0703c00ff0ffffe60000fffffdceffffff98cff8000198001b9df3000337f957f803c00038007f8007fc3f3e319ff861f0450f0f30ea801fe00ff000ff81fe001ff0ff00000000000003fc03c066067fffc00000000007f8000000
  | 6, 11 => 0xf0f0cf1579fc1f0ffffffffe01fe1fccffc0001e1f81c0f000000001f9fffffffffc0007fffffffc001f07fffffffffff00f019fffc1f0f0fc0e07801fe0000000000199965b9df3332b37fffff803fc003fe06600066c32a
  | 6, 12 => 0xff007f8007fc0cc000ff87f601c000f3c0070000000000007c1e1fffe3ffffc03c06606707c3c3c0381c007f87f33f300e6007ff803a00fff005001fe3f0f03fff8ffe01e1f70300001fe187c11400000000187f803fc0007c07f8007fc3ff
  | 6, 13 => 0x666596e77cc00a019811c7ffff0c3e0fe1e1e61df0c3fffe00001fffffc03fffe078000000000000000007ffc030000666596e77ffccfcdfe5c000000f3c000000000000003fffffff81fff3ffffffffffffffffffff73bffffffffffe
  | 6, 14 => 0xcccca00000039ccccfbedffe000000000000001ffffe000333fe8001fc00000000000007ffffffffffffff800007fff00000fff801c1f0fffc0e079fffe1fccffc03fe01ffe00fc03ffc01e000e73003cf07dd7878678abcc
  | 6, 15 => 0x7fe596e7700000000001c1f0f0fc0e07801fe1fccf0ffc01fe001ff03fc003fe1f980003332cb73b8000000032ae3ff807fff07f00fff0ef801c630ff0c0e0881e1e01d40c3ffffffffe3ee800000000000e00003cf07c000000000000
  | 7, 0 => 0xe00078640700000cc0fe07e639cc00f3c1f75e1e19e2af3ffc01fe187ff17fc003fe1ffff803fc003fe07f8007fc3ff1ce78079f8fbbf0f0ff15f9e000000c301c640000000000003fe0069a002000cd4000007fffc000000007ffff990000
  | 7, 1 => 0xfffffffffffff0f0f30ea860380000c301f64000000000038c67ffffffffc3c3cc3abff8000333efb73bf87860003cc00ffe67ffee7fccfffcdfe54000000cb2006e0199400f003fc07fe007ff07fc00ffe3ff80003fc30f822fffffffffff
  | 7, 2 => 0xffff999a69188333350001a9c1f0f0fc0e07801fe1fccc8b83ffe1f9bc0f003fd7f99f9ffffc00000000000001900000000667ffee7fccccacdfe540000000000001999959bfcabffffffffffffffc03c066060f83c3c0fc7e180000000000
  | 7, 3 => 0x1ce60079e0fbac0c0800061001ff00fff007e01fe000c003fffe000000003fffffffe007ffffffffffff800007ffc03ffff800007fff00000000001ffff000000001ffffffffffc000000001fffc0000000001f07c3c3f0381e006607f33f3
  | 7, 4 => 0xe0607c0603c00fc0fc67c639ccccf3cdff5f9e19fbafbffffffffffffff3332b37e00707c30320301a007f87f33220000000000000f0f0c000001c1f0cccb2dcef99ff5fffca80001fffffb903fffff361ff71fcfc3f0383e807f87f77f3
  | 7, 5 => 0xffe67ff9e7ffa00000000001c1f0f0fc0e07999ff5ffffcfff99fffffffebfffffff5fffffff33efb7fffffffffffef1ce6667df0fbafcfcef157dffffcffffcfffdffff9ffeffc0001ffffe0003c3c30001e60e733332cb73bfe7e77eff2a
  | 7, 6 => 0xfff8787e0703cffff0ffe7e639cc0030c031060608600317ffffffffffffff3f3bf7ff78070333ecb73fe67e57effeb1ce67ffff8fbaf0f0cf1579fc1f0f0ff0fc7d81ff1feefeffc01ff965ffdc00000000000e73003c0001c7878678abc3
  | 7, 7 => 0xfcfe7e7ff7ffffcffeffffffffffcc000dc81ffffffffcabfffffffffffff33febffffdf07c3c3f0381e00660663322fffffff9e7ffaffffffffffffe00fffff0001fffffff0ff3ff99fff7dfffffff3bffffff07c3c3f0381e007807823c3
  | 7, 8 => 0xe0f8000000000ccffafff801fe00cccb2dcefff995fffcabf3f9ffffffefbffffffddfffffff332cb73bffffffffc00e0f87ffff8000ffffffe67f9fffffffff1f75fffffffffffffffffffffffffffffffff9ffffffffffffffffffffffff
  | 7, 9 => 0xe0f87e7f9703cccffafe67f7ffff00c301c65ffffffffc2bfffffffffffffc3ff3fddfffffffff2cbffbffffffffffffffffe7f97e7fffffffffff7fffffffffffffff995ffffffffe0000000003fffc3ff800707c3c3f00000007f87f33f0
  | 7, 10 => 0xfffffffffffc0ffffffffffffe0033000230066000640354739801e780003c3c33c55e67ff33ffcf3ffd7878678abcfe0f87e7f97e7f00000000001f9fc000000001e1ff9fee003fffffffffffffffffffff957ffffffffffffffffff8abff
  | 7, 11 => 0x1ce67ffff8000ffffff157f80000000000000000000000000001fffff80d3fffff319ff707c3f3fcbf3fe666566ff2afff87fffffffcfffffffe7fff9fcf0ffcff7de1e19e2af3fffffe1f800003fffffffff8707c0c0d00804001981900d1
  | 7, 12 => 0xe000000000000f00f0400039ccc0fbcdf7de1f99faefbf83e00000000000000000000707c3f3fcbf3f807f87f33f3fffffffffffffffffffe67fe00003334d00006666a000353fffffffffffff300033619500003ffffc7197ffffe0abfe
  | 7, 13 => 0xfcfe787e0703cf0ffcff77e7fe00ffcb2ffef999959bfca80001e1f800003ffffc001f80000003c00000007800003c0e0f87e7e07e7cccff0ffe7f7ffffcccb2dcef999959bfcabffffffffffffffffc3ff9fffffffffffffffffffffffffc
  | 7, 14 => 0x1ce6006180e32f0f0cf15615c1f0f0fc0e079ffffffccfcfffffffffffffc03303319917f8000000000000000000000ffff800000000ccccacdf801fe00ffcb2ff81ff995ff0fffffffe1ff9fefbfffffffffffe7f3c3ff3fdf00000000000
  | 7, 15 => 0xfffffffffffffcccca000651ffffffffffffffffffff0ffffffffffffc0f3ffffffffffff800000000007fe657ffc000000787e0000000000000001fff0ffff2ffffffff5ffffffffff8190180d3ffffffff910e73333efb7fff878678abcf
  | 8, 0 => 0x1ffffffffffffffffffffff3fffff999640003ffffffff940070003cc071d6078478abcb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb7bffffffcd67aaaaf89fd18b880555147f3140001420a3e4a55ffffe1403ffffd581fe7ffffffffffffd5557d4fe8fb7bfd5575c867fffffdffae12400ff5140a01feaa0ac0ff3a101e0a01ca6155543f81f9fffffffffffffd5557d4fe8f
  | 0, 1 => 0xb7bfd5575c867fffffdffae1f480ff514ef31feaa1fc0ffd7398abe78feebc3c33c55e7fffffffffffffd5557d4fe8fff407fa8a7fd8ff550ff87ffd1f0f0fc0e578abfe1fccfcedeff555d7219eaaabe27e007fffeaabae433ffffffffd70
  | 0, 2 => 0x252ae66596e77ccccacdfe55fe80ff514ffb1feaa1ff0ffd7398abe78feea8283285547db802a80024207faa86fc170ded57ffffbf98ffffff707fe4a55888a290cf999959bf4824801fea281403fd541581fe74203c140394c2aaa87f03f3
  | 0, 3 => 0x48402aa8a37980000020051eb880555147f31e0a01e20f3d7100aaa28fe63d5543dc1ffffffffffffffffffffffffff6dff80575faff00aafa9f806b9cc55f3c7f75e1e19e2af3ffffffffffffffffffffffff8bdfc3ebfc6b3d555780fc0c
  | 0, 4 => 0xde407fa8a3f98ff550f707ffd1f0f0fc0e578abfe1fccfcd7310abe78fe63c3c33c41e7fd203fd453bcc7faa87f03ffe8f8787e072bc55ff0fe67e6b9cc55f3c7f75e1e19e2af3e4a55ffffe1403ffffd581fe7fa03fd453fec7faa87fc3ff
  | 0, 5 => 0xb7bfd5575c867fffffdffae02e0f0f03f1a875401e033033fffffffffffffffffffffffef203fd451fcc7faa87b83ff10842af9e0500f0f0c500799252aaaaeb0001ffffeac05c0000000000000155541580b8747c3c3f0395e2aff87f33f3
  | 0, 6 => 0xb7bffffffcd67fffffdffff9fe80ff514ffb1feaa1ff0ffffd01fea29ff63fd543fe1fff4703c3c0395c2afa87f23f3c8f0787e032b855ff0f647e76f7ffffffdeef5555f13fa39b5aa00001ebfc00002a7e01ae70157c51fdc7878078a3cf
  | 0, 7 => 0xbf80575802700aaf007801fffffffffffff5555f53fa3edefffffffbddffffff7ffff5bdfeaabae433fffffeffd70e8d0787e0729855ff0fe07e74b75fcff2dcefbbff5bfffebebf5fffffdef2aaabea1947c94abffffc2807ffffab03fc
  | 0, 8 => 0x58e42af9e37b8f0f0cf0479f0120f0fc00000abfe0ac0fc3a3e1e1f81caf157fc3f99f9c94abffffc2805555780028c92957ffff8500fffff5607f9f480ff514ef31feaa1fc0ffffd01fea29ff62a8002a6147db957ff6da6b3ffeed6ffffc
  | 0, 9 => 0xff407fa8a7fd8ff550ff87ffffffaaaeb90cf5555f53f0028c675418701143c3cc3aa18484a3d7ff02807affe2b03fc48e02878032b850f00f04787fe80ff514ffb1feaa1ff0ffedefffffff359ffffff7fffe51dfeaabae03387d7f877c30
  | 0, 10 => 0xbf80575802700aaf0078012520fffd40a01fffe0ac0ff0000000000000155541580b874203c140394c2aaa87f03f35c402aa8a3f98f0500f1079ff880f5514ff31eaaa1fe0fffffffffffffffeaaabea7f47c9423ffcf02807ffae2b03fc
  | 0, 11 => 0xff407fa8a7fd8ff550ff87ff252afffff0a01ffffeac0ff3a3e1e1f81caf157fc3f99f9dbdffbbbef73bfffffefff7a92957ffff8500fffff5607f9bc80ff5147f31feaa1ee0fffebf5fffffdef3ffffff99fffe203d5453fcc7aaa87f83ff
  | 0, 12 => 0x252a800006a770000089f804b9cc55f3c7f75e1e19e2af3fffff555d7219ffffffffeb86d6a8ccd348c41999a9900d55c59aaaebbf9df05a3f12f9eb8c455d347f75e1a11e2af3fffffffffffffeaaabea7f47e4203c140194c2aaa87b03f3
  | 0, 13 => 0x5ce62af9e3fbaf0f0cf1579eb9cc55f3c7f75e1e19e2af3e4affffffe149fffffd59ffe518cffd75fbee878798756bfdad53bbaeb798333353205beb8c4555147f75e0a01e2af3fa1a1e0a01caf155543f99f98000155451bcc0000000028f
  | 0, 14 => 0x5c402aa8a3f98f5550f707fe4a55cccb2dcef999959bfcabffff555d7219ffffffffeb87fa03fd453fec7faa87fc3ffe8f8787e072bc00aa0a865064a55888a290cf1111513f00094ab91945a9df3332b37f915bdfffffff7bbfffffeffffe
  | 0, 15 => 0x48402aa8a37980000020051fd1f0f0fc0e578abfe1fccfcdb5aa00001ebfc00002a7e018bdc03eb506b25555000f00cff40550004840ff550ff82e14600aa00080801e0a01d00c3a3e1e1f81caf157fc3f99f9fd7ebfffffbde7ffffff33ff
  | 1, 0 => 0xb7bffffffef77fffffdffffdb5aafffff2b11ffffeec0ff57398abe78feeb83833855c7ffa02a80024207faa87fc170e8407aa8a779855550fe07fe4a55cccb2dcef999959bfcabe101eaa29de63d5543f81fffffffffffffffd5557d4fe8f
  | 1, 1 => 0xc84078280329855550f607e7fffffafebf5fffffffffffce82e141581009157fc3798b83ea0375453fec7e2a07ec3ef00002aa8a3798555505607fefbddddfbefffff9f9dfbffbfa3e1e1f81caf157fc3f99f9ffa03fd453fec7faa87fc3ff
  | 1, 2 => 0x5ce02af8a3fb8f0f00f1479fd0c0f0d00e570abaa1fc8fcfa3e1e1f81caf157fc3f99f98b8003c0506a05500000c00cffffd5575c867ffffffffae16f7feeefbdcef5555f13f82894ab99965b9de2222a27f0551dfeaabae03385557847c00
  | 1, 3 => 0xfffffffffffffffffffffffe91c050f006570abea1ec8fcc94ab99965b9df3332b37f95747c3c3f0395e2aff87f33f35ce62af9e3fbaf0f0cf1579eb98855f3c7f31e1e19e20f3edeff555d7219ffffff7feb80000155451bcc0000000028f
  | 1, 4 => 0x92957ffff8500fffff5607f9fffffffff9acfffffffffff339cd54186eae83c3ce9d419f4703c3c0395c2afa87f23f392957ffff8500fffff5607f8b8c055d147f71e1a01e28f3c94ab99965b9df3332b37f951916b0f23719a33662e63326
  | 1, 5 => 0x92957ffff8500fffff5607f890800000065300000040000d21000000042200000080000f4703c3c0395c2afa87f23f3fffff777dee77ffffffffef4fad5dddb6fffff9b95fbffbffffffffffffffffffffffff92cab3196772866332e6c32a
  | 1, 6 => 0x252ae66596e778888a89fc15ffffffffffffffffffffffff7bddffffefeebfffffdd5ff92957332cb73be666566ff2a92957ffff8500aaaaf000519fffffafebf5fffffffffffcfa10140001000155543f80b87fffffffffffffffffffffff
  | 1, 7 => 0xfffffffffffffffffffffffffff0fffd4fff9fffe1ffcffc94ab99965b9df7776b7ffbd2c72157cf1bdc787867823cfded57ffffbf98ffffff707fe2000555140a01e0a00a00f32dc01fea29bd43fd5437e1ff0b83d694add6dd500780ce83
  | 1, 8 => 0x252ae66596e77c8c8ac9fe156f7ffffffdeefddddf9bfebb23c1e1f80cae157fc3d91f9e4703c3c0195c2afa87b23f36d6aaaa8a7fff00000a9fd1eb880555147f31c0801c20e3c94ab91945a9df3332b37f917ffffffffffffd5557d4fe8f
  | 1, 9 => 0x5ce02af8a3fb8a0a00a1451eb880555147f31eaaa1ee0fffffff555d7219ffffffffeb8242014140194c2aaa87b03f35ce62af9e3fbaf0f0cf1579fd1f0a0ac08048abfe1fcc5c3fffff5fd7ebfeaaabea7f41dbdfffffff7bbfffffeffffe
  | 1, 10 => 0xb7bfd5575c867fffffdffae1fffffafebf5fffffffffffcedc7f5e1ff351ebc3fc3ee1e7fffffffffffffd7d7fcffcfb7bffffffef77fffffdffffcb9cc55f3c7f75e1e19e2af3c02fe015d6009d57ffd59eb8747c296b522922aff87f317c
  | 1, 11 => 0xe847f8295f29b5555ffe1fe7252afffff0a01ffffeac0ff16100aaa28de63c1403c01e7ae20155451fcc7aaa87b83ff58e02af8a37b8f0f00f0479f6f7faaaeb90cffffffbff5c2defffffff359fbbbbf37fd6747ffc3faf95faafffff3ff3
  | 1, 12 => 0xb7bffffffef77fffffdffffc4a55999a6b3df999959bf697fffffffffffffffffffffffef7baaabac4117fffffba970ffffffffffffffffffffffffb5aa2224900006666a6401400000aaa28de6155541581ffc94abffffc28077777a203ac
  | 1, 13 => 0xfffffffffffffaaaafa9fd1f6f7faaaeb90cffffffbff5c3fffffffffffffffffffffffee203d5451fcc7aaa87b83ff5c402aa8a3f98f0500f1079fd1f0f0fc0e578abfe1fccfcc5c7e1e1fe351ea82bc06e0636a0000003d6c0000054c003
  | 1, 14 => 0x252ae66596e77ccccacdfe55ffffffffffffffffffffffff7101eaa28fe63d5543dc1ffae20155451fcc782807883cfded57ffffbf98ffffff707fffe80ff514ffb1feaa1ff0ffffffffffffffffffffffffffffffffffffffff7777f6ffaf
  | 1, 15 => 0xfad57fffff798ffffffe07feb880555147f31e0a01e20f3fffff555d7219ffffffffeb87e7f3d7ff3fdf7affe7fbbff6d6aaaa8a4d6700000a9fd19d080f0500e530aaaa1fc0fccd4abbbb6dbddff372b77ff72e7fd57ffdfdff87d7f8bfcf
  | 2, 0 => 0xfffffffffcd67ffffffffff8631955f3c8a8be1e18b15f33a3e1e1f81caf157fc3f99f9ae73157cf1fdd5050650aa8fe8e07878072b855f50fe47e7f880f5514ff31eaaa1fe0ffd2380a1e00cae00280281141fffffffffe6b3ffffffffffc
  | 2, 1 => 0x5ce62af9e3fbaf0f0cf1579eb9cc55f3c7f75e1e19e2af3febf5fffffdef3ffffff99ffae73157cf1fdd7afae7babff4840000001088555507602e2b9cc55f3c7f75e1e19e2af3c94ab11145219f3332b37e907fa03fd453fec7faa87fc3ff
  | 2, 2 => 0xffffffffffffffffffffffffd080f0500e53000001500a0e82e1e1f8188d157fc3799f92e730028a04117878678a940a3bfd5575c0675ffff5efae0b880555147f31eaaa1ee0fff6b546669a46208889480042f47c3c3f0395e2aff87f33f3
  | 2, 3 => 0x252ae66596e77ccccacdfe55b5aa3334d2310eeeeaec07d7fffffffffffffffffffffffa420155451bcc0000010028f8592f87e0084355ff0579fe1252aaaaeb6531ffffeac05cfffffffffffffeaaabea7f4792957332cb73bccccd4dfe5a
  | 2, 4 => 0xe84078280729855550fe07e7d0d0f0d80e578abba1fccfcfb5abf9b65fbff7776bffffd900030100310822220660322a31fd5075c0470f0ff0eb8614a55fcdb2dcefbbbb5bfffe894abbbb6dffff3332b37fd7da0f2943f26835287e07983c
  | 2, 5 => 0x14a62af9e2f32f0f0cd1579dfffffffffffff5555f53fa3c02fe015d6009c02abc01e006f7bbffffdfdd55557d0aa8fb7bfd5575c867fffffdffae04a55cccb298cf999959bfca296ebf9fe5b9df77feb7fffd7fffeaabae433ffffffffd70
  | 2, 6 => 0xffe67ff9e7ffafff5cffd7fff5aafffffef315555f500a3ff101eaa29fe63d5543fc1fff4343c360395e2aee87f33f35ce62af9e3fbaf0f0cf1579e0000000000000aaaa0ac05c3a341e1f81ca6157fc3f81f9ae70157c51fdc7878078a3cf
  | 2, 7 => 0x58402aa8a3798f0500f0079ffffffffffffffffffffffffe8c675418701157d7cd7aab86f7bbffffdfdd7fffffbabff4be1ad781b2f95af03f0cf864a55cccb2dcef9191593fc2adcabffb6dbddfff76b7ffff242000000194c00000100003
  | 2, 8 => 0x6d6aee6d97effdcdcafdffd7ffffffffffffff5f5ff3ff3d7188aba68feebc3423c55e78b83c3c0fc6a1ffaafabcd7c92957ffff8500fffff5607f8b9cc55f3c7f754b4b94eaafc02feabffedefc02abc01f47ffa03fd453fec7faa87fc3ff
  | 2, 9 => 0xb7bffffffef77fafafd9ff9dfe80ff514ffb1feaa1ff0ffe8c675418701156968d62aa0431999b1c571961e1ce1ab1a5cc02af8a3f98f0f00f1079e0000000000000aaaa0ac05c3a3e1e1f81caf157fc3f99f9ffa03fd453fec5500054c28f
  | 2, 10 => 0x6dd500575fad800aafa980064a55cccb2dcef999959bfca85c1e1e07e350ea803c0660651dfeaabae03385557847c007d6aeeedb7ffffcdcafdffde0800444105c2180801820c29739801450208bc3c33c54a036b5400003d7f8000054fc03
  | 2, 11 => 0xb7bfd5575c867fffffdffae1d1f0f0fc0e5780154150ca0c0efe155d6019c2aabc03e0000003332c820066665220328a3a65551440620fa5c0ed061fffffffff9acf5555f53fa33a101e0a01ca6155543f81f9ffffffffffffffd7d7fcffcf
  | 2, 12 => 0xffffffffffffffffffffffffffffaaaeb90cf5555f53f000000000000000000000000001ad7777efb7bbfe7e76effee92007fedb0500ffdda5607f9bdeefffff7f75fffffeeaffedefffffffbddffffff7ffff7fa03fd453fec7faa87fc3ff
  | 2, 13 => 0xbfaafffb7bf00aaf007d1f2455ff5140a4ffeaa0acfff04211bbf7c1403f3f39501f63d3683c0ffbde55007d4300f05bf80575886700aaf01f8014633aa0c3808a1e1e61d50c17380abe28fee3c3c03c51e7d18cea830e02285051845400
  | 2, 14 => 0xb72affedb6f77ffddadffffc437f00aeb80ce0155e11f0024a55ffffe1403ffffd581fe494abffffc2807ffffab03fcfad57fffff798ffffffe07ff0000f05000000aaaa0ac0fc3f3f9ebff9fefbd7ff3fddffdbdfeaabae433fffffeffd70
  | 2, 15 => 0xf8407aa8a7798f5550fe07ffffaafffffffb1fffffff0ffdb5aa00001ebfd55543ffeb98a530028a04117878668a940e8f8787e072bc55ff0fe67e6017f00aeb004eabffeacf5c3a301e1e01ca6157d43f81f9ffeabffffffec55557d4c28f
  | 3, 0 => 0x92957ffff8500fffff5607f86b5dddfbe9acff9f9dbbffb121019996452233332990194fff33ffcf3ffd7ffae7febffe8f8787e072bc55ff0fe67e6b880000001001e0a01e205012100a0a00ca6141403c01e1ae73157cf1fdd7878678abcf
  | 3, 1 => 0xb7bffffffef77fffffdffffcbfcf5ff3f7ff7f5e1fe3bf3d7100aba68fe63c3423c41e7ffffffffffffffffffffffff5ce62af9e3fbaf0f0cf1579fffffeeefbdcef5555f53f8280254015d6000002abc000007fffffffffffffffffffffff
  | 3, 2 => 0x68680000072bc55550fe62e6fbddddfbeffffd9d9ddbfebdf501baa29ff63f1503f61f7d18cea830e022870718654205ce22af9a3fbaf0f08f1579e0000555140a0000000000a328c675418701143c3cc3aa182e73157cf1fdd7878678abcf
  | 3, 3 => 0x7deeeefdf7ffffcfcefdffde084444c305c658181182ac2adefffffffbddffffff7ffff76fd7f3fcbf7feeffd7ffffb252ae6e5b6f77ccccacdfe5db5aafffff0a01ffffeec0ff094ab81901a9dd1330337f917fffeaabae433ffffffffd70
  | 3, 4 => 0x5ce62af9e3fbaf0f0cf1579ffe80ff514ffb1f4a01f30f3c94aa89861b9df0302327f852e73157cf1fdd7afae7babffff6affedb7fffffddafffffe4a00cc410dca1988819b0ca894abbbb6dffff3332b37fd7f47c3c3f0395e2aff87f33f3
  | 3, 5 => 0xfffffffffffffffffffffffeb88c5553c7f35e0a19e22f3ffffffffffffffffffffffffb6b5400003d7f8000054fc03ca5111020908803031220022b9cc55f3c7f75e1e19e2af3edeff555d7219fbbbbf37e902e73157cf1fdd5050650aa8f
  | 3, 6 => 0xff47ffa9fffdbff55fff9fffffffffffffffffffffffffff7901fea28fe63fd543dc1ff92956322ca633e666566fd2817078781f8d43aa00f0198186b5dddfbedeefd9d9d9bfeb85c1e1e07e350ffd57d5e6be7fffffffffffffd7d7fcffcf
  | 3, 7 => 0xa73bf7679ee77cfcfbcffe74421188082808a18184195083afe7f5f87cbf57ffcffbbf9f4683c3f0394c2aff87f03f3ff407fa8a4d40ff550ff87f94633aa0c3808a1e1e61d50c3a3e1e1f81caf157fc3f99f9fff33ffcf3ffd7ffae7febff
  | 3, 8 => 0x4c62000003aba00000a15006017f00aeb004e0155e00f0005c1e1e07e350ea803c0660652dd7f3fcb73be677566ffaaa5bafe7f96e7788aaa89fd154e77aa8e390cf9f9f79ff4c002e001580009002a80018007c7e3d7ff3bde7affe7f33ff
  | 3, 9 => 0x14060281e0d02a000c011019d1f0f0fc0e578abfe1fccfcd73feabffefeffd7fffddfff901430320311a22660663322fffffffffffffffffffffffffe85ff514ffb7feaa1ff3ffff3e1ebfa9fef3d7fc3fd9ffbef7557cf3ffff87867cffcf
  | 3, 10 => 0xa319d5061c0450f0f30ea861252afffff0a01ffffeac0ff3fffff5fd7ebfffffffffff9dbdfffffff7bbfffffeffffe05bf80575886700aaf01f8014e77eecf3dcef9f9f79ffcebffffffffffffeaaabea7f47aff3d7fcfdffdfd787f8efcf
  | 3, 11 => 0x5cfe2affe3fbef0facf1779efbddddfbeffffd9d9ddbfebc108889860b8ca02022055054bcbfffffc6a1d555780ce8cffffffffffffffafaff9ff9ffffffffffffffffffffffffd7398abe78feeb83833855c7f4343c360395e2aee87f33f3
  | 3, 12 => 0xe8f8787e072bc55ff0fe67e7dbf5f0fc0f5feabfe1ffffcda1a000001caf000002a1801ed6a9ddd75bcc1111290028ffffffffffffffffffffffffffe80ff514ffb1feaa1ff0ffffdabfea29fffffd543fffffffffeaabae433ffffffffd70
  | 3, 13 => 0x252ae66596e77ddddadffef4240a0300d02004400a0000124a55dddf61003ffffd581bc7fffffffffffffd7d7fcffcf252ae66596e778c8ca8dfc544a55cccb2dcefbbbb5bffde8dcbf9f97fbddfbb33f37f977fffeaabaec77ffffffffd71
  | 3, 14 => 0x7deeeefdf7fffa8a8ea9fd1ffeb3ff5d7ffbbfebe7ff5ffc94abbbb6dffff7776b7fffff47c3c3f0395e2aff87f33f30000000000000555505602e1ffffaaaeb90cfffffffff5c2debbfff7dbddffff7b7ffff7d7eaaabae0127ffffff3170
  | 3, 15 => 0x44440440241252afffff0a01ffffeac0ff288655418700103c3cc388182c72157cf1bdc787867823cfe8f8787e072bc55ff0fe67e62f2f0f27f1a875445e0330312380abe28dee143c03c11e7b6b5400003d7f8000054fc03
  | 4, 0 => 0xdad5191a49088333353201a2b9cc55f3c7f75e1e19e2af3ff501faa29ff63f5543fe1ff80530028a001100506002800e8fff87f5f2bf55ffffe7fe64a55888a290cfbbbb5bff5c2defffffffbddffffff7ffff0b83c3c0fc6a1d500780cc0c
  | 4, 1 => 0x5ce62af9e3fbaf0f0cf1579e0000000000000000000000017390abe78fee3c3c33c51e7d18cea830e02287879875430e8407aa8a779855550fe07ff673baaaeb808bffffebd55c2deffffffffffffffff7ffffc10888810400001818810010
  | 4, 2 => 0xdad5199a69188333353201aa0000555146f3000000000a3c0000000000000000000000075fcfebf0f97eafff9ff77f3a018500604004050f00e20604b7fccefbdcef99ddf9bfca97398abe78feebc3c33c55e7ae73157cf1fdd7afae7babff
  | 4, 3 => 0x58c42af9e3798f0f0cf0079fffffaaaeb90cfffffffff5c002fe015d6009c02abc01e002e73157cf1fdd7afae7babffe8faf87f172bf55ffafe7fe64a55cccb2dcef1111513f82ad6fbfbffdbddff7ffb7ffff6d6a8ccd348c41999a9900d5
  | 4, 4 => 0xfcfe7affe7fbef5ffcff77fe2c0e0f03f1a055401e022032defffffffbddffffff7ffff005e802bac012005578030004840000001088111103200a206030a003008214006011003f399ebe79feebd7d73fd5ffae73157cf1fdd7878678abcf
  | 4, 5 => 0xb7bffffffef77fffffdffffdffccfff3cfff5ffeb9ffaffe4a55ffffe1403ffffd581fe0000155451bcc0000000028fa5bafc7f14867ddffadfffe0b9cc55f3c7f75e1e19e2af3fffff555d7219ffffffffeb864683c3f0194c2aff87b03f3
  | 4, 6 => 0x252ac44514867ddddadffae0b9cc55f3c7f75ebeb9eeaffc02fe015d6009c02abc01e002e73157cf1fdd7878678abcf252ae66596e77ccccacdfe55fff0fffd4fff95554153ca3fe3f1ebff9def3d7ff3f99ffffffeaabafd7fffffffffd73
  | 4, 7 => 0x111101200a1fffffffffffff5555f53fa3e4a55ffffe1403ffffd581fe6d6a888924000111129000005de6aaf9e3ffbf0f0cf1df9f252afffff6f31ffffeac0fffa3e1e1f81caf157fc3f99f99ad7733aeb73bfe7e76eff6a
  | 4, 8 => 0xe8f85056072bc55ff0fe62e7d0b0f05c0e538aabe1fc4fcd73feabffefeffc3ebfc5fe7ee7b3d7ff1fdd7affe7babff6d6a80000486700000a9f801d1f3f0fc3e57aabfe7fcdfcd7398abe78feebc3c33c55e7c0483f3fc82006effd2b03f8
  | 4, 9 => 0xff407fa8a7fd8ff550ff87fe421100000808a00000115003fd1ffea7fff6ffd57ffe7ff92d5773ecb73bee7e56effea5ce62af9e3fbaa0a0ca1551e4a55cccb2dcefbbbb5bffdebff99ffe79ffebffd73ff5ffc94abffffc2807ffffab03fc
  | 4, 10 => 0xfff87ffea7ffcffff0ffe7feb9cc55f3c7f75e1e19e2af3f23c1e1f80cae157fc3d91f9a46a800924844001129000015ce62af9e3fbaf0f0cf1579eb9cc55f3c7f75e1e19e2af3e4a55ffffe1403ffffd581fe7fffeaabae433ffffffffd70
  | 4, 11 => 0x92957ffff8500fffff5607f9fe80ff514ffb1feaa1ff0ffd73feabffefeffc3ebfc5fe7fffffffffffffd5557d4fe8fa31155061c0400f0f30e8060017c00ae8004c0155800e00094ab99965b9df7372b77fb57fa03fd453fec7faa87fc3ff
  | 4, 12 => 0xfff87ffea7ffcffff0ffe7fe4a55888a290cf999959bf483fd67febafff77fd7cffebffc94abffffc2807ffffab03fc252ae66596e77ddddadffef5ffaafffffffb1fffffff0ffffdabffb6dffffff76bfffff92957332cb73be666566ff2a
  | 4, 13 => 0xb7bffffffef77fffffdffffdffaaaaaeb9081fffffff05c3ffffffffffffeaaabea7f47dbdffebfaf53bfffffeffff2dee67ff9e3fbafff5cf757ff6f7ffffffdeeffdfdfbbffb93188aaa28fee80000285547800000000000002828030030
  | 4, 14 => 0x252ac44516a77ccccacdfa45d1f0f0fc0e578abfe1fccfcd7398abe78feebc3c33c55e7ed6a8ccd348c4191929800c5e8e8787c072bc55fd0fe67e76f7ffffffdeeffffffbfffface77fffff1517ffffd7abfe4108aa830c00007879830030
  | 4, 15 => 0x5ce62af9e3fbaf0f0cf1579eb9cc55f3c7f754141942aa3d7398abe78feebc3c33c55e7ae20155451fcc782807883cfe8f8787e072bc55ff0fe67e62e050f0361a87540140330300000aaa28de600000000147c94abffffc2807ffffab03fc
  | 5, 0 => 0x252aeeedb7fffccccacdff5e0000000000000000000000017398abe78feea828328554792957332cb73bc444544fe0ae8f8787e072bc55ff0fe67e7fffffffffffffffffffffffffffff5fd7ebfffffffffff9c94abffffc2807ffffab03fc
  | 5, 1 => 0x17050781f8d40aa00f018019fffffafebf5fffffffffffcc5c1e1e07e350ea803c066066f7bbffffdfdd55557d0aa8f6d6a800007aff00000a9f8064a55cccb2dcef999959bfca973baabe78feffc3c33c5fe7fd7ebebfaf95e7ffffff33f3
  | 5, 2 => 0xffffd5575c867ffffffffae00a050000010860000003300094aa00001a9dc0000227e015bdffbbbef73bfffffefff7affffffffffffffafaff9ff9fd1a0f0fc0e530abfe1fc0fcdb5aa00001ebfc00002a7e01fffc3fff53ffe7fff87ff3ff
  | 5, 3 => 0xe8f8787e072bc55ff0fe67e6421100000808a00000115003ffffffffffffeaaabea7f47ffffeaabae433fd7d7fcfd40a319d5061c0450f0f30ea8604a550000090ce0000113f0036b546669a0400cccd4c806a0b97c3c0fc6b3d500780fc0c
  | 5, 4 => 0xff407fa8a7fd8ff550ff87ff4633aa0c3808a3e3e63d51c3ff81ffe29ffe3ffd43ff1ffc94abffffdbcc7ffffab03ffffffd5575c867ffffffffae14633aa0c3808a1e1e61d50c28c675418701143c3cc3aa187fa03fd453fec7faa87fc3ff
  | 5, 5 => 0x9200550000000ff5505602e1d1f0f0fc0e578abfe1fccfcd73feabffefefe82abe85f47f47ffc3faf95faafffff3ff3b7bffffffef77fffffdffffd0120a0ac00000abfe0ac05c24a55ffffe1403ffffd581fe2e7fd57ffdfdfd0557d0be8f
  | 5, 6 => 0xbf80575802700aaf0078004a55888a290cf999959bf4824a55ffffe1403ffffd581fe00000000000002aaa82b0170b7bfff7fdee77fffffdffff4b8c455d347f75c1811c2ae3e08444408200000c0c4080082e73157cf1fdd7878678abcf
  | 5, 7 => 0xe8faf87e072bf55ff0fe7fe62e0f0f03f1a875401e0330300000aaa28de600000000147d1846a820a02287869075430e8fd787f5f2bc55ffffe67e66b5dddfbedeef5151d13fa38dcbf9f97fbddfbb33f37f9702814300c8621c400500cc08
  | 5, 8 => 0x7deec45554867fcfcefdfac16f75ffff6deefffff5bffffa4a55ffffe1403ffffd581fe494abffffc2807ffffab03fcff407fa8a7fd8ff550ff87ffb9ecf5ffc7f75ebff9eeafffa3e1e1f81caf157fc3f99f9db957ff6db7bbf766566ffae
  | 5, 9 => 0xe8f0787e072b855ff0fe47e7252afffff0a01ffffeac0ff05c1e1e07e350ea803c0660677bdea830fd7f87879d7fc33e8f87afea77bc55ff0fe67fe0000555144e2000000000a3973dcabffefeebc3ebfc55e7ed6abffffcac47ffffbb03fd
  | 5, 10 => 0x280a050000000000019bdeefffff7f75fffffeeaffffffffffff359ffffffffffe7feabffffffec7ffffffc3ff5cc42af9e3f98f0f0cf1079ffed0ffd94fff9ffba1ffcffff901fea29fe63fd543fc1fff47f3c3fa395f2affe7f3bf3
  | 5, 11 => 0x6d6a800007aff00000a9f807ffa0fffd4ffb1fffe1ff0ffc5c1e1e07e350ea803c066067ffffffffffffd5557d4fe8f92957ffff8500fffff5607f89080000002110000004000064a55ffffe1403ffffd581fe7fffffffffffffffffffffff
  | 5, 12 => 0x502800000843000000198016f7ffffffdeeffffffbffff8d6bb11555219ff3f3b77eb0494aabebfc2807ffffab017cff627fe9a7ffaffd58ffd7ffb480ff5146f31feaa1ec0ffc000000000000155541580b874203c140394c2aaa87f03f3
  | 5, 13 => 0x17060781e0d42aa00c0190180000555146f3000000000a3c5c1e1e07e350ea803c0660600001110413080000000020aa319d5061c0450f0f30ea8614600aa0008080beaa0bd05c17398abe78feebd3d33d55f7ae73157cf1fdd7070670ab8f
  | 5, 14 => 0xffffd5575c867ffffffffae0017f00aeb004e0155e00f0036b55ffffe5622aaabc80146d1ceea8b2e0228797b87543000002aa8a37980000000051e4a55dddb6deef999959bfeb800660018600140028c00a007fa03fd453fec7faa87fc3ff
  | 5, 15 => 0x2aa8a37980000000051edad500000f5fe0000153f00ffffffffffffffababfa7fc7ae73157cf1fdd7878678abcfff40772086e50ff550ff86f52f2ffffff1a87ffffeaf3ff048141e07e1402a803c000063fb7c3c0fffffd5007d4fc0f
  | 6, 0 => 0x5ce62af9e3fbaf1f1cf357bffe80ff514ffb1feaa1ff0fffebe1fffa9def3fffc3f99ffed6a8ccd348c41999a9900d5252aee6d97effccccacdff57ffccaaa2890c5ffeb9ffa5c000aa00000009c0000001e007ffffffffffffd5557d4fe8f
  | 6, 1 => 0xff407fa8a7fd8ff550ff87feb9cc55f3c7f75e1e19e2af3db5ab99965fbff3332bb7f95ae73157cf1fdd7878678abcf00bf80575802700aaf0078016f7ffffffdeeffffffbffff800002220846200000000042ae62157cf1fcc787867883cf
  | 6, 2 => 0xffffd5575c867ffffffffae04a55dddb6ffff1111513fa3edefffffffbddffffff7ffff2e73157cf1fdd7070670ab8fffffd5575c867ffffffffae00000000000000aaaa0ac05c3fd01fea29ff63fd543fe1ffffffeaabae433ffffffffd70
  | 6, 3 => 0x252ae66596e77cdcdacffe754b75ecef2dcefbbff5bffde8001e00056000c0003c006007ffffebfafd7fffffffffff35ce62af9e3fbaf0f0cf1579eb8c455d347f75e1a11e2af3ffd01fea29ff63fd543fe1ffffffeaabae433ffffffffd70
  | 6, 4 => 0x252ae66597effccccacdfe57ffffaaaeb90cfffffffff5c2deffdddf7b9dfbbbbf37f956f733ffcf1fdd7ffae7babff48400888211880000020010a4a55dddb6ffff1111513fa3c94abbbb6dffff3332b37fd7ffa47fd453feeffaa87fd7ff
  | 6, 5 => 0x5a450180691882200520000b257ffffff0a4fffffeacfff3fdabffb6dffffff76bfffff929562228a433e666566fd205ceeaafdf3fbff0f8ef17f9eb9cc55f3c7f75e1e19e2af3c0000aaa28de600000000147ffffeaabae433ffffffffd70
  | 6, 6 => 0xff407fa8a7fd8ff550ff87ffb5aa3334d23106666a640357f3f9ebff9fefbd7ff3fddffd1802a800202005000044000fffffffffffffffffffffffeb9cc00a2810454141942a003ffff5f5ff359ffffffffebe0b83c280ac421d500780cc00
  | 6, 7 => 0xfffffffffffffaaaafa9fd1f4b75a8ae290cfbbff5bff5c24801fea281402a8000001467fffeaabae433ffffffffd70e8f8787e072bc55ff0fe67e7b5eafffff6f71fffffec8fffffffffffffffeaaabea7f47f47c3c3f0395e2aff87f33f3
  | 6, 8 => 0x252ae66596e77ccccacdfe54dad500000f5feaaaa1fff5cf6b546669a4620cccd4c806adb957bb2cb73bffeed6fff7a00bf80575802700aaf007801ff88fff3cffb1ffeb9ff0ffe4a55ffffe1403ffffd581fe76a03f1443f6c6eaa87fc3fb
  | 6, 9 => 0xff407fa8a7fd8ff550ff87ff4e37aa0c3908e1e1e61f70c3ff55fffffff63ffffffe1ffdb956aa28a433ffeed6ffd70a319d5061c0450f0f30ea86090800000021100000040000573dcabefafeebc3cb7c55e7fffffffffffffd5557d4fe8f
  | 6, 10 => 0xe8f8787e072bc55ff0fe67e76f7ffffffdeeffffffbffff894ab98821b9df3110337f957fa03e9403d6c7faa87fc3f3a319d5061c0450f0f30ea861fe80ff514ffb1feaa1ff0ffc000000000000000000000007fffeaabae433ffffffffd70
  | 6, 11 => 0x50500500281d1f0f5fd4ef78abfe1fccffc0000a0a00ca600000000141fffffffffe6b3ffffffffffc1707afa9fbfdbaa00f019d1fd1f0f0fc0e578abfe1fccfcc94ab99965b9df3332b37f957fa03fd453fec7722076c3af
  | 6, 12 => 0xff407fa8a7fd8ff550ff87feb1c855f3c6f7141419408a3c5c1e1e07e350ea803c06606747c3c3f0395e2aff87f33f300b700575802200aaf0050006e1f0f03f9a8f5401e137030000000000000000000000007fa03fd453fec7faa87fc3ff
  | 6, 13 => 0x252ae66596e778888a89fc154677aa0c380ce1e1e61df0c1b5aa00001ebfc00002a7e01800000000000000000000000252ae66596e77ccccacdfe54210855f3c0a0141418000a33fffffffffffffffffffffffffffffffff7bbffffffffffe
  | 6, 14 => 0x252ac44514867ccccacdfa40fbddddfbeffff5151d53fa3e4a55ffffe1403ffffd581fe00000000000002aaa82b01706d6a800007aff00000a9f807f5f0fffd4ef79fffe1fccffc02fe015d6009c02abc01e002e73157cf1fdd7878678abcf
  | 6, 15 => 0xb72affedb6f77aa88a89fd1dd1f0f0fc0e578abfe1fccfcffd01fea29ff63fd543fe1ff92957332cb73bc444544fe0a21bf80575c06700aaf08f8014630aa0c080881e1e01d40c3ffffffffffffeaaabea7f47ae62157cf1fcc5050650828f
  | 7, 0 => 0xe840786c0729855dd0fe07e7bdeefffff7f75f5f5fe2af3ffd01fea29ff63fd543fe1ffffeabffffffec7ffffffc3ff5ce7aaf9fbfbbf0f0ff15f9e4a55cccb2dcef1111513f828025400492000000894000006d6aaaabac0007ffffbb0170
  | 7, 1 => 0xfffffffffffffafaffaffd7eb8c455d347f754101142aa3e8c67febafdf743c3cc3ab5f9ad7777efb7bbfc7c76cffce25bfe677dee77cceefcdfe540055008a2004e0111400f003fd07fea2fff67fd54ffe3ff80000000000002aaa82b0170
  | 7, 2 => 0xdad5199a69188333353201abd1f0f0fc0e578abfe1fccfcfa3f5e1f93caf157fd7f99f9a42000000000000000100000252ae66596e77ccccacdfe544a55888a290cf999959bf483ffffffffffffeaaabea7f478b83c3c0fc6a1d500780cc0c
  | 7, 3 => 0x5ce62af9e3fbae0e0ce1571e017f00aeb004e0155e00f0036b54444920001dddd5d80b87ffffffffffffd5557d4fe8f6d6a800007aff00000a9f807ffffaaaeb90cfffffffff5c0000000000ca600000000001f47c3c3f0395e2aff87f33f3
  | 7, 4 => 0x68e8687c072bc54fc0fc67c6fbccddf3cfff5f9e99fbafbffffffffffffffbbbbfb7fd7f47c383b0311a2aff87f33721084005140000f0f0c500281dbf5ecef2dcefbbff5fffdeade55fffffbd43fffff7e1ff74fc7c3f0397eaaff87f77f3
  | 7, 5 => 0xffe67ff9e7ffaaaa0ca9d51fdbf5f8fe2f5ffbbff5ffffcfffddfffffffebfffffff5ffffffffffffffffffffffffff5ce66efdf3fbafcfcef557dffffcffffcfffdffff9ffeffe4a55ffffe1403ebebd401e63ef7733aeb73bfe7e77eff6a
  | 7, 6 => 0xfff87d7e07afcffff0ffe7e6b1881130c231060608600317ffffffffffffffbfbff7ff7b6f5773ecbf7fee7e57effebdef77ffffbfbafafaff1579fd9f4f4ff0fd7dabff1feefeffdabffb6dfffeaa22aa7f47ae73143ca1d5d7878678abc3
  | 7, 7 => 0xfdfefefff7ffffdffeffffffffffeeefbdcefffffffffdebffffffffffffffffffffffff47c3c3f0395e227707633a3ffffffffffffffffffffffffffaafffff9a81fffffff0ff3ffbbfff7dfffffff7bffffff47c3c3f0395e287d07c33c3
  | 7, 8 => 0xedfad45714867ddffafffae1fed5eecb2dcefffbb5fffdebfbfdffffffefbffffffddfffffffbbbef73bfffffffff7afafd7ffffc524ffffffe67f9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 7, 9 => 0xe8f87e7f976bcddffafe67f7ffffeeefbdcefffffffffdebfffffffffffffffffffffffffffffffffffffffffffffffffffff7fdfeffffffffffff7ffffffffffffffffffffffffffe1555812193fffc3ff8b8747c3c3f020122aff87f33f0
  | 7, 10 => 0xffffffffffffffffffffffffb480331042310662206403557398abe78348bc3c33c55e67ff33ffcf3ffd7d7867cebcfedfafe7f97eff88aaaa9fd17f9fca0ae8904debff9fee5c3fffffffffffffffffffffffffffffffffffffffffffffff
  | 7, 11 => 0xdef77ffff8d22ffffff757f9252aaaaeb00015555e000002caf5fffff9cd3fffff799ff76fd7f3fcbf7fe677576ffabfffd7fffffffcfffffffe7fff9fcf5ffcff7de1f59f2ef3ffffff5fd7219ffffffffff864680c0d00844089981900d1
  | 7, 12 => 0x48e000500002050f00f04280f9dcd5fbcff7de9f99faefbfa3e141581009002a82a180076fd7f3fcbf7feeffd7ffffbffffffffffffffffffffffff252a3334d02006666a240353fffffffffffffbbbbfb7fd7cb5bbffffd7997ffffebabfe
  | 7, 13 => 0xfcfe787f47abef5ffcff77e7fed5ffdb6ffffdd995dbfebe4a55f5fd60003ffffd581f80040143c00000287802803c0edf87e7e87efcddff0ffe7f7ffffeeefbdcefddddfdbfcabfffffffffffffffffffffffffffffffffffffffffffffff
  | 7, 14 => 0x5ce62271c2e32f0f0cf15695f5fafafebe579ffffffccfcffffffffffffffbbbbfb7fd7ffa02a80024205500054c000ffffd5575c867eeeefedfa41fe80ffdb6ffb1ffbb5ff0fffffffffffffffffffffffffffe7f3d7ff3fdf5055654ba8f
  | 7, 15 => 0xfffffffffffffeeeefedff5ffffffffffffffffffffffffffffffffffffffffffffffffffb56aa28a433ffeed7ffd708090787e0000000aa0000501fff5ffff6ffffffff5ffffffffffd5dd7a9dfffffffffb93ef7777efbffffc7c77cffcf
  | 8, 0 => 0x1ffffffffffffffffffffffffffffdddf7319fffffffffbc2671153cc1f5d6878478abcb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 95 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 95 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1027 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1027 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1027 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1027 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 11 0) :: stateWiresD n (ids >>> 11)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 11 0) :: stateWiresS n (ids >>> 11)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 1
  | 7 => 171
  | 8 => 95
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x44dfdc1d
  | 7, 0 => 0x4ff74e764ddd2f934c76b658497ae6654238d4a842281bed421dfd1941f4c3ec41c9edef3e29e5f33d7fd1de3d79f0be3c5a87423b54e5a039b5888337230fee36fff846343e2e1c330fd5ca32f7a626327e91ab2ff1a14d2fab20bf2eecde952e8bd2fe2e51cea52db8c1c32d2626e52c6796e52bb7946e2a0e87c727531fb926cf67d3249f76b323981680228d49a2220049b521aab8b821811b9d20e5525020cdd0011dd37b561d5ce72518780cfb1838238b1677a17614cb53df130cb9c812344f22122108601002ae950fd0eae90f3ad1d20b9916730b20270b099b0d3f091783d60894833f07c4f17b060a6a3f04bc78390286d2bd00ddacaa002bd691
  | 7, 1 => 0xbd0f724abbacd4a2ba28122bb98de3f4b7599c14b73af671b3a760c3b1bad7c1b14d27d4b1209a82af18598aae532b4aad46f683ad081b71ab658904a9873909a890d603a64ac84ea11191f49f1ecaed9ee8402f9d693aad9a3a2cdd9937aee3973c9ebe97033c9d95c5ea9c956f33f79085ce4d8faa386b8eac1c1c8da84cb88da82eed8d6196138c9120fe8b41cc588afb01f28a6c67b389a815928146080f800163fe7d6d98b07b2df68d787d4dbb72ba791d70c409cc6da735336d9071996d0f56f16889e073668d86cd65cee4de64b2fce363e0daa362ccf2c460fd27c85fc444005d2738d75c35b7855c19f36459b50b9858ff5b21588dd5fc53f4d428
  | 7, 2 => 0xffa51c9efcef2995fb48ea22f5fe56ccf5c820e0f473714bf0efa983ebc13645eb5b6847ea43a18aea27aeb4e804970ae6d02b6de3d1af63e2aef3d6e270f368e0943642df9f142bdf752a01debad3e1dcf3e258dc1e7956db89aee9db640746db126aabdaeafa2fd70629ebd4f9c91cd4d75b0cd40fa247d29feb48ceb9b6ddccf611f9c8894cafc8024131c7e3b267c439c78cc412c2bac3f6374ac1816788c03691f8be31eb63bd343ab3
  | 8, 0 => 0xab2c30bba31aba409b53d30196d0746a95cf9faa92e93b1e9222e7708e6174548c564a1f8a5c003186ca8c498552cf17847d64f584515c627df89e587b9511f57b42f736762e800a75835276748f851c73ce2ab66ffad12e6fdeeb236dbc6b37687be4eb6673a3f364fe0ced62c0d36d60e2837260b4fdac5d931383586cdc5d55eec6f453064a7250a5f51e4999d4f84518904744bce07c41063c8740c7e7073ef80327375cae673674907335758c3a353ad8eb31cd2cc22eada9342dbc729b298a64c9281f543524ebbc021aea0a4d166637bb15d5932113753dcd134c04e30f1efb710e0eabe20dd52f76060e4837053879fc0373a72900e490f200e34df1
  | 8, 1 => 0xf6288c93f4d53b27f4062968f3b5d1abf27bd459f110d2ecf08bbb4af023cf4bea6b2033ea52f08fe2a438f4e04b7191def13f23d9ce1a0cd8a178c2d20732cdd037d80ccf539ec1cad798a1c8d4d1d4c6961c3bc319c056c2838668bf203be4beaa9bedb8c5c946b2f317fab1c03c6daec60e88ad2b887fad236b49
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | 7, 2 => 0x0
  | 7, 3 => 0x0
  | 7, 4 => 0x0
  | 7, 5 => 0x0
  | 8, 0 => 0x0
  | 8, 1 => 0x0
  | 8, 2 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 125 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 125 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 918 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 912 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 918 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448))))) (range_split (range_split (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672)))) (range_split (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848)) (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912))))))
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
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2704 : ∀ i, 2704 ≤ i → i < 2720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2720 : ∀ i, 2720 ≤ i → i < 2736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2736 : ∀ i, 2736 ≤ i → i < 2752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2752 : ∀ i, 2752 ≤ i → i < 2768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2768 : ∀ i, 2768 ≤ i → i < 2784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2784 : ∀ i, 2784 ≤ i → i < 2800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2800 : ∀ i, 2800 ≤ i → i < 2816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2816 : ∀ i, 2816 ≤ i → i < 2832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2832 : ∀ i, 2832 ≤ i → i < 2848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2848 : ∀ i, 2848 ≤ i → i < 2864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2864 : ∀ i, 2864 ≤ i → i < 2880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2880 : ∀ i, 2880 ≤ i → i < 2896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2896 : ∀ i, 2896 ≤ i → i < 2912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2912 : ∀ i, 2912 ≤ i → i < 2928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2928 : ∀ i, 2928 ≤ i → i < 2933 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 2928 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2933 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720)))))) (range_split (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))) (range_split (range_split z7_816 (range_split z7_832 z7_848)) (range_split z7_864 (range_split z7_880 z7_896)))) (range_split (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split z7_1056 (range_split z7_1072 z7_1088))))) (range_split (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 (range_split z7_1200 z7_1216)) (range_split z7_1232 (range_split z7_1248 z7_1264)))) (range_split (range_split (range_split z7_1280 (range_split z7_1296 z7_1312)) (range_split z7_1328 (range_split z7_1344 z7_1360))) (range_split (range_split z7_1376 (range_split z7_1392 z7_1408)) (range_split z7_1424 (range_split z7_1440 z7_1456))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 (range_split z7_1520 z7_1536))) (range_split (range_split z7_1552 (range_split z7_1568 z7_1584)) (range_split z7_1600 (range_split z7_1616 z7_1632)))) (range_split (range_split (range_split z7_1648 (range_split z7_1664 z7_1680)) (range_split z7_1696 (range_split z7_1712 z7_1728))) (range_split (range_split z7_1744 (range_split z7_1760 z7_1776)) (range_split z7_1792 (range_split z7_1808 z7_1824))))) (range_split (range_split (range_split (range_split z7_1840 z7_1856) (range_split z7_1872 (range_split z7_1888 z7_1904))) (range_split (range_split z7_1920 (range_split z7_1936 z7_1952)) (range_split z7_1968 (range_split z7_1984 z7_2000)))) (range_split (range_split (range_split z7_2016 (range_split z7_2032 z7_2048)) (range_split z7_2064 (range_split z7_2080 z7_2096))) (range_split (range_split z7_2112 (range_split z7_2128 z7_2144)) (range_split z7_2160 (range_split z7_2176 z7_2192)))))) (range_split (range_split (range_split (range_split (range_split z7_2208 z7_2224) (range_split z7_2240 (range_split z7_2256 z7_2272))) (range_split (range_split z7_2288 (range_split z7_2304 z7_2320)) (range_split z7_2336 (range_split z7_2352 z7_2368)))) (range_split (range_split (range_split z7_2384 (range_split z7_2400 z7_2416)) (range_split z7_2432 (range_split z7_2448 z7_2464))) (range_split (range_split z7_2480 (range_split z7_2496 z7_2512)) (range_split z7_2528 (range_split z7_2544 z7_2560))))) (range_split (range_split (range_split (range_split z7_2576 z7_2592) (range_split z7_2608 (range_split z7_2624 z7_2640))) (range_split (range_split z7_2656 (range_split z7_2672 z7_2688)) (range_split z7_2704 (range_split z7_2720 z7_2736)))) (range_split (range_split (range_split z7_2752 (range_split z7_2768 z7_2784)) (range_split z7_2800 (range_split z7_2816 z7_2832))) (range_split (range_split z7_2848 (range_split z7_2864 z7_2880)) (range_split z7_2896 (range_split z7_2912 z7_2928))))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1456 : ∀ i, 1456 ≤ i → i < 1462 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 1456 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1462 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432))) (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split z8_496 (range_split z8_512 z8_528)))) (range_split (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split z8_592 (range_split z8_608 z8_624))) (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split z8_688 (range_split z8_704 z8_720)))))) (range_split (range_split (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 (range_split z8_784 z8_800))) (range_split (range_split z8_816 (range_split z8_832 z8_848)) (range_split z8_864 (range_split z8_880 z8_896)))) (range_split (range_split (range_split z8_912 (range_split z8_928 z8_944)) (range_split z8_960 (range_split z8_976 z8_992))) (range_split (range_split z8_1008 (range_split z8_1024 z8_1040)) (range_split z8_1056 (range_split z8_1072 z8_1088))))) (range_split (range_split (range_split (range_split z8_1104 z8_1120) (range_split z8_1136 (range_split z8_1152 z8_1168))) (range_split (range_split z8_1184 (range_split z8_1200 z8_1216)) (range_split z8_1232 (range_split z8_1248 z8_1264)))) (range_split (range_split (range_split z8_1280 (range_split z8_1296 z8_1312)) (range_split z8_1328 (range_split z8_1344 z8_1360))) (range_split (range_split z8_1376 (range_split z8_1392 z8_1408)) (range_split z8_1424 (range_split z8_1440 z8_1456)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 63 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 63 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340281934239850659266775599055550545920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102212__k11_aux

theorem PEqualNP.Outside.V_meta_102212__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281934239850659266775599055550545920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281934239850659266775599055550545920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102212__k11_aux.upper, PEqualNP.Outside.V_meta_102212__k11_aux.lower⟩
