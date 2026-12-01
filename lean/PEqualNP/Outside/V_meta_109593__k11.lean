import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109593__k11_aux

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

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffcccc888800000000000000000000ffffcccc888800000000000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff000ff000000f000f00000000000fffff000ff000000f000f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffcccca8a800000000000000000000ffffcccca8a800000000000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffccccff8800000000000000000000ffffccccff8800000000000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffff000ffa00000f000f00000000000fffff000ffa00000f000f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcccff000000f000f00000000000fffffcccff000000f000f00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffcccffa80000f000f00000000000fffffcccffa80000f000f00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_115
def pairsG : List (Nat × Nat) := [(19, 83), (34, 98), (35, 99), (48, 112), (49, 113), (50, 114), (51, 115), (66, 98), (67, 83), (67, 99), (80, 112), (81, 83), (81, 113), (82, 83), (82, 114), (96, 98), (96, 112), (97, 99), (97, 113)]
def r1sG : List Nat := [19, 34, 35, 48, 49, 50, 51, 66, 67, 67, 80, 81, 81, 82, 82, 96, 96, 97, 97]
def r2sG : List Nat := [83, 98, 99, 112, 113, 114, 115, 98, 83, 99, 112, 83, 113, 83, 114, 98, 112, 99, 113]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [106941755125858, 107001649783408]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7807e0f8f218f9f0daafff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d6feafaf2baf9f1daafffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 44), (24, 88), (28, 60), (28, 92), (36, 44), (40, 44), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (72, 88), (76, 92), (76, 108), (80, 88), (80, 112), (84, 92), (84, 116), (96, 112), (100, 108), (100, 116), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 24, 28, 28, 36, 40, 48, 52, 52, 56, 56, 72, 76, 76, 80, 80, 84, 84, 96, 100, 100, 104, 104]
def r2sG : List Nat := [44, 88, 60, 92, 44, 44, 112, 60, 116, 60, 120, 88, 92, 108, 88, 112, 92, 116, 112, 108, 116, 108, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [92582790573168, 92480115584088, 57296280377388]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x65563edd
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22220000222200002222000022220001111111111111111000000000000000088888888000000008888888800000004400440044004400440044004400440202020202020202020202020202020211110000111100000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3a8c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x1e3e77ff800f80fe180f8bcd98ce83c000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2befe77ffd4afd4feba5fafdd99ded7dd4a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f0, 81, 85)] (by decide +kernel) (by decide +kernel) low_115

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f00, 80, 88)] (by decide +kernel) (by decide +kernel) low_115

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (21, 85), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 44), (37, 45), (40, 44), (41, 45), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (69, 85), (72, 88), (73, 89), (76, 92), (76, 108), (77, 93), (77, 109), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (84, 85), (84, 92), (84, 116), (96, 112), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117), (104, 108), (104, 120), (105, 109), (105, 121)]
def r1sG : List Nat := [12, 13, 21, 24, 25, 28, 28, 29, 29, 36, 37, 40, 41, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 69, 72, 73, 76, 76, 77, 77, 80, 80, 81, 81, 81, 84, 84, 84, 96, 97, 100, 100, 101, 101, 104, 104, 105, 105]
def r2sG : List Nat := [44, 45, 85, 88, 89, 60, 92, 61, 93, 44, 45, 44, 45, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 85, 88, 89, 92, 108, 93, 109, 88, 112, 85, 89, 113, 85, 92, 116, 112, 113, 108, 116, 109, 117, 108, 120, 109, 121]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [58400036640812, 89185957981269, 61797354263852, 89288567434352, 89185892445272, 111382753204268, 62798081388588]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1420e686
  | 5, 0 => 0x72cc069b5b281999575f3ccb2cb8253b08498a0f
  | 6, 0 => 0xab927ca7ab48fb9b8b63455073bf584e37fc57c620e0c8c4
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000cccc00033333333333333330000000000000000cc88cc88cc88cc88cc88cc88cc88cc8b0303030303030303030303030303030cccccccc00000000cccccccc000000033003300330033003300330033003300c0c0c0c080808080c0c0c0c0808080833330000333300000000000000000000
  | 0, 1 => 0x333333333333333300cc00cc00cc00cc00cc00cc00cc00cc30303030303030303030303030303030000cccc0000ccccccccccccccccccce2222222222222222222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x348b05328a05932485372165352405
  | 6, 0, 0 => 0xc37248603248053748b663728a6637248063752466
  | 7, 0, 0 => 0x3724866
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fc07fe1fcffffff800000fc873ffe5dff0f383c8787e7ffc0007ffe00f0003f7819fb0f0030878786003fc0000000
  | 0, 1 => 0x7fffff0fffc087e604f0c7c3787818ffc03fffffffcc8732e65596
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaffd7ffe1fcffffffd5615cfd9f7ffedfff5f393caf9fe7ffe4a87ffea3f5127f7a9ffb5f2938af9fa7aaffd7d5615c
  | 0, 1 => 0x2a9ea30aed80856004a0c6c35060185500282a9ea3cc8f32e65596
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd985026491fc4ed243bd525e19f38be9
  | 6, 0 => 0xc3e03a50aa938d875c549113328aca9e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x90100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 44), (14, 46), (24, 88), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (36, 44), (38, 46), (38, 102), (40, 44), (42, 46), (42, 106), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 98), (70, 102), (72, 88), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 88), (80, 112), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (96, 98), (96, 112), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 14, 24, 26, 28, 28, 30, 30, 34, 36, 38, 38, 40, 42, 42, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 70, 72, 74, 74, 76, 76, 78, 78, 80, 80, 82, 82, 84, 84, 86, 86, 96, 96, 100, 100, 100, 104, 104, 104]
def r2sG : List Nat := [44, 46, 88, 90, 60, 92, 62, 94, 98, 44, 46, 102, 44, 46, 106, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 98, 102, 88, 90, 106, 92, 108, 94, 110, 88, 112, 90, 114, 92, 116, 94, 118, 98, 112, 102, 108, 116, 106, 108, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [110321845033072, 57296312492588, 85994344295522, 94687761411160, 94894692510808, 59503926467628, 110321844366448]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x639e4333
  | 6, 0 => 0xfb022fcef1c05751ef1d8f74c9dcc0d177c76deb54c670e04d54fdfa4900c2cb01993be9
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888955551111555511115555111155551112aaaaaaaaaaaaaaa800000000000000055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282855554444555544440000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00ab400140014001400140014001400140000002aaa80002aaa80002aaa80002aaa8505050505050505050505050505050500000000aaaaaaaa00000000aaaaaaab41414140000000014141414000000002aaa80002aaa8000000000000000000000000000000000005555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4317f56432e7564217d564327c563217b56432a756421759684321764632156
  | 7, 0, 0 => 0x4321756
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcccde65b72803ff37ffedfeffffff8000003fc0001ffff0000ff007fe03f38003f9e070ff1cf0f10783bcc03ff36000000
  | 0, 1 => 0x1fff0187e3c000003c00000f3ff00ff801fc0f8c3c3be1f10c00ffff80003fc7000001e0e0000ff000000000000001ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x25cccde65b72adfff7fffedfeffffffd5726b3feaaa7ffff5392ff567fe03f3a157f9ea76ff5cf0f12f8fbcedfff7f55c9ac
  | 0, 1 => 0x17aa0185624012143c0aa36f36d00a9801fc0e8c3c3b41c10c00555600002b1728284be3e5392ff5655602b0000000aa3653
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x5f2f28d5
  | 6, 0 => 0xd37497c9a2731a4ea17fd5a814e06d24
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x90100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (14, 46), (15, 47), (19, 83), (21, 85), (23, 87), (24, 88), (25, 89), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 44), (37, 45), (38, 46), (38, 102), (39, 47), (39, 103), (40, 44), (41, 45), (42, 46), (42, 106), (43, 47), (43, 107), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 98), (67, 83), (67, 99), (69, 85), (70, 102), (71, 87), (71, 103), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (80, 112), (81, 83), (81, 85), (81, 89), (81, 113), (82, 83), (82, 90), (82, 114), (84, 85), (84, 92), (84, 116), (86, 87), (86, 94), (86, 118), (96, 98), (96, 112), (97, 99), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121)]
def r1sG : List Nat := [12, 13, 14, 15, 19, 21, 23, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 66, 67, 67, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 81, 81, 82, 82, 82, 84, 84, 84, 86, 86, 86, 96, 96, 97, 97, 100, 100, 100, 101, 101, 101, 104, 104, 104, 105, 105, 105]
def r2sG : List Nat := [44, 45, 46, 47, 83, 85, 87, 88, 89, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 44, 45, 46, 102, 47, 103, 44, 45, 46, 106, 47, 107, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 98, 83, 99, 85, 102, 87, 103, 88, 89, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 88, 112, 83, 85, 89, 113, 83, 90, 114, 85, 92, 116, 87, 94, 118, 98, 112, 99, 113, 102, 108, 116, 103, 109, 117, 106, 108, 120, 107, 109, 121]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [111356981506146, 65108773787692, 87098167667810, 94899004255320, 89496000932949, 59503926204460, 89401444360787, 63901889811756, 111421373438064, 94687777205592, 58400119350828, 89401511652437, 110287536608098, 64004967453996, 111421372771440, 43221706102828, 82717300829282, 111421406015586, 65005694578732, 89384264477784, 111382836172844, 85994360745314, 94899004517464]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 4
  | 6 => 272
  | 7 => 1637
  | 8 => 869
  | 9 => 50
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfe3a571efbbdb8afdf2adce281f93861
  | 6, 0 => 0x3d0c03c13ceb1f663c1297ee3be758163b2557323a2b4a4039bcc43237e1ea7f3701c371360b9e8835610952352bac0633f3285b33288aab3185c4933148fe662c03d4642b04c0c42a6a2e9c29574af62435d0ba242e5c07225ba2a7220579de20df12ea2077854e1f29a4241e9148991e3915411db284aa1ce734631ca7590f1b7493ec1b2988081a52723217f6bf5a16fc8e3116d59ea516bee7c615d683c114fd1ab314ee7c7814705970146b1aaa1392437d1382e79a116cc9c8115db22c1065c9940cddf47609f48b8a09f2270009e98c530666d2090503f8d104c3552d04a8b020049de71004760b2e03e4567201c6b55201b1e6520134d5d801219ede
  | 6, 1 => 0x76a08983756cf263750e85da7475fd16719fd18170e5ac2b7096cdb57009635a7003b4226f617d356ec8616b6e4ea3886ddacbff6d4d492d6bbb556e6b770f5369eb2818692586a968e6fd9e6679060463ca4ca0622bb4b861b820905f0090775e29367e5d438e725c058f6f5bba091b5b595d1e5963b4e2594311d458dfd3db58ac2422579a9c4c55f236df558f3e645574edfe543927a5531b6d5d509eceee4f7133104f601bea4ec15f264d8cac274c71d1634c30a11e4b9ab39a4ae46dbe4a219f0049f20a0d4844d78c481a4f0247321a0b46851837442b1c4743f9a17f426a073f426174834256378b41ec0e6c406b1781404d2b703f77e2873e3d0d68
  | 6, 2 => 0xc18e893ec03cb864bfcbb69dbf2e0c2ebf124d30bc8729cebbb0a5a5ba980e8db96108cfb950e19fb89c1280b76cdc37b59a087cb3bac327b39f2554b3444b07b29f0e17b06512e1af913678ad651213ad5bb07cacf4bd2bab7d4f88aa84e510aa2698bba60f0c79a39d4429a1f67768a14bfd7da03c5d079e238c2b9db5efcb9d684e6d9b5f445199fbfad599cd5d7a994691889744335994ba53a5914badec910f91e990e420508ed357c08cf978fa8cdb9e198c284dca8b7cb6c78a1123be8914ae4d890aa9b088d9d2ec88ad20b1862492dc828f471680b97c6b802fb1347eac98b87e23e54c7db695667d864b2a7cd850b17c60249c7840adb176b1b247
  | 6, 3 => 0xf43e5c13f2bdf9f3f2901be5f2713393f246bf21f1cfc59ef113fff8f039aa4df02e48aceed31d13edbc9b7cecf8ef00eac90ecfea528520ea2c4a91e9ce8a4ce70c35d4e704dad0e4e29818e437d733e3320c1fe32aa96de3157cc8e2aed25be2848f6ce27c3b7fe22d9c04e10368b7e0a58563e05d2cebe05c3e2fe056e2e1dfd69ddedfcad65bdf4548b4dcecb04cdcab9879dc0e82b0dafb0c80d9206c68d8df1580d8cc6918d8b0dfb5d8a206fed6e44dc0d62a94aad4ecb1fdd44e2b65d12d4ba0d0a5f6add09c9440d07fd519cf8ef8eccd8550f9cd2ee47bcbd1ca3bc9502930c81fe2abc5bfd845c5b86fc9c5955ac4c496f006c37c480dc3392905
  | 6, 4 => 0xff71b981fe716923fe0460d1fdb72b8dfcea0229fc2f10befbde38dbfa7dbec0fa4d87aefa03775cf926e751f7644e26f7576656f6bd15bcf5d78a13f490ecd5
  | 7, 0 => 0xa8682730a5779500a5460ed0a3ba75e0a3627780a35e04f0a33c4030a16031a0a15f3e70a03363809e8b8d709e815d909cbe13e09928d3a098f4acd08ff05a50898c72f0891d3ec0854b33408439c0e07f0224907b3f6a5076ca8b50752c675070a077a06eb86ba06cb4f90067b72fa06702c4b063b5b34061fa53005fab79005e0128305d95f5205d5497305b0d54a05ad6d9105356f3f0531292b052e909a047e33be044817e303d1490503bc41f303b4ae7b03ac647f039fdf87034829b802c3a51a0217f6ea01f2ab5901db182601d9bbc601c1c8eb01844485017a500801520e14012c01f601261974010daddf00e3454100bd33700066f19e002bf108
  | 7, 1 => 0x13b0aa6913870ab2137d159a13525e14130fd46b130d36ff1307e7a912bb50e512a42c2b1295148f12473506123adc0e1217d2181217d09b120d0f3e11a581a2119b4df51198e55d1194913011775f70115b71501153214a1129b4bb110d860010e7060f10c2f5051092fa65107ee145105fae6e10087fa610042c160f944e600f4dab8f0f00e8f20eda3acc0e9dbf290e9ae28d0e6fa2b50e262e370e1556d90e150fb00dba13390daa57250d8014360d2627730cd582ae0c5044100c33e2950c22cb6f0ba10a2d0ba052fb0b66c6c60b5267ab0b37ca880b31ff410b2989630b20eeb60b0bcbd80af567840ad222a80ad0f4b90ac3c2f00abee11f0a91bd83
  | 7, 2 => 0x1d73a4101d4ec1ff1cdf080d1caf01861ca7503e1c98c68b1c7cdbcc1c71e4881c60ea6b1c5bf2c51c58d3871c3f3a7e1c355ec21c2ddfdb1c1b4f211bf5e1041be5404a1b8667f21ac96d751ac2fba41abab8251a8af6b41a5e9e631a3cd7d1195cd3261913f0f7190d62d618b82046188ddd571881bb0a1833f094181c0ca31815c0da180d010817f3691517e67a6017e63dee179f56e0175e0d3116ebb48e16aed34e16672ff016658c1a166030cc163044fe162664671625dedb15eb2b8c15e1007b15c9631715a27d0d158ea45c15622a0e15501372152e33751527cf5b14ec006314e9bf2214ba806414a271321475d86e1441992f143cdd4213f61b8c
  | 7, 3 => 0x265d76572650a4c82636069326089d152604191425fe02b425de164a25b64e9e25771f2b256d331d25490c78251ff9a024fefc2624a7126b249ed592246cacb8245a8f7724226c1b23e7ab3f23daf1f323daaaca2346bf04233cdc41231f235d231151c222fa8dcb22cbbd57225358f322296db421f97daf21e8668921dba33e21b89a8621af3d442174f911214186472119934a210621ad20df12ea20d44a1520b16fa020ae554020a9d5a320a3fdbf208cfc25204a2fe52022f7f52014f6c6200418631fdd55ed1fd811c61fc8aafc1f72cf5a1f5c86281e8624621e22fe391e1e96c61e15127d1e142fe71e01f7391df8bd821db97ebd1d8ba0af1d74b63d
  | 7, 4 => 0x2f996bda2f3605002f30353c2f01caf22eeb9d9e2ee83a8a2edfd7012ea2529b2e920c8b2e5488252e30869a2e2d98992e25c9652e00737b2dfeff862de1a7bd2d9ef2452d63ce3e2d4018832d3b36c72d36a8552cfc34a82cf1b2a32cc663a72c76e7bc2c6000622c46766c2c3c23272c0e6a0c2c0bc31d2bebff812bc18b0f2bc090202bbf38c12b57f9062b2ee6b12ae907422adb17f52a994cca2a6230c02a5c92ff29e3487529c92c4f296ceded2931c029290b1ed129018c1128e7344628c747de28b5ac2028b48a2f289969d02891e9e228727a442839bed827e586f32773b8db274327e3272a95882718bc64268b5817267a268c26668a4326628f8f
  | 7, 5 => 0x3b0d46bc3af7f12a3a7944eb3a6769953a15bdcf3a0ea20039f0b0df399419c3395d73d23927368d390a1faa390150a3386169bc3846089137ed4d1737e5cc9b377e35a036c2c61036ae2358369a158a366f70bd36630e69365c1b03365aa9d43652973f35d2ac593582d567356e6ab7353188ad352a8abe350338fa34f5a8ff34e5111d34d99d8934b1ebf234a6bbf3347ab70e345fed0e343f2e57336bcf103315346132f95b2332bf0662328181fc328060c9326d8559325fc72432385ea932268585318250eb31292e7f30f8a76830ea050630c1874830be63353084f21b3056d5993043c965300cc5472fff7d9b2ffe65202fbed9f72fa77c282fa0901b
  | 7, 6 => 0x45cebaee459acc524598f8e74588bb0045553f88454df6fc44c5664a448f6a41446036eb43dd4b3943da3c2743a169a24398d6e6436df6ca436494dc434e2aa443438258432d4a3a42e5da05428bfec142749ce7425cbab841f812fb41dca50e41ba6c9041639961415f7a8a4157f2a1414eaa5040d2088b40bdba3d406ff8b6406011a83fc23a413f8ec7693f746fcb3f66c3a93f61959f3ec585cf3e9706b43e956d863e7ea2cb3e5784fc3e47a3103e43a00d3e4366243e2281c93dff59f23dd4e5803dbcd7213dab0aa53d8a0a303d6d90453d49fa513d3953f53d1eba793cbe34743cabcc2d3c763adf3c5936f63bce382f3bc6ce883b8dcaae3b614e5e
  | 7, 7 => 0x4f8361d94ec40e8a4ea8df604e4bff764e04f6154deb255e4dd2f6ac4daf738d4d9dd3c94d9065bf4d7ce0cc4d6c88044d4045134d32f97f4d00fea84cdeec904cd215fd4cd089404cc975b84ca055284c9e3ebe4c83a5fa4c04f3214c0247bc4bda97b44bd606374b730a184b5bdbda4b5668024b4d97c54b4b224f4b38e61c4af7ca634ae021dc4ad8304c4abd17144a94580e4a80849f4a77870c4a38a5ba4a2528ee4a1f059f49dd75b7498c6bec495953bc494dc8ea49372780491384b748a6f85548a0f85a48977e174884a17c48697c6e485aadf048471d1647e2b92d47bc7a9a47670017472ee20346eb99b4467018b6464e6ea446250cd2461875a5
  | 7, 8 => 0x5a9e3d925a9b17455a3f1ea55a25d2055a170aed59fde2ca59e3868559cc6a3c59cac03a59b96e7759a76ea159936b9e596704bc595a8fb5593190ac59091d725821f3d657973c49578360915744d1d6571ac8f056c6a0c756bd3f8856b5173b56b3e7e056b3893556ac506156996fef562077c35600458e55eca32755e5f96d55c1e828556ef3b354ff35225497707f5463fdb55452cfc05442c4755422d80d541639a454101a5e53da855c53d021ab5392541d5374d844536a91e253580fea533f520a532dee8452f5349d52f0824e529eb812529265b751bd3112517d032a50ffbcde50a8957350977e4d503ee0055025c54b50216f3b4fc893494f9b58fd
  | 7, 9 => 0x6501af0364e4a61b64cfb056647651c3642cf16c640ea7736403b65763f6989a63d7187c637cb39063686534632f3cb5630a18df6309a56b62f2ad8e62ef82f362d1bbfe6296de486252acaa6236c44d61eb1f0e61c56d4a61c4729c6176ff93612176f4610e0eaf60fcf78960fb732f60b4ef9f602730d05fd6473d5fc99ec35fa1511e5f57bf115f4173ee5f24d4995efdb0f25eeead255ee1b02f5e7af0d55e7a70745e5e39bd5e2af37d5e240f755e0501665dfd2e695ddd122b5d8215b45d3cf1d25cdf973d5cc5affb5c90bf815c8581a55c6f06355c4483305c1a795b5bf5f1cd5beaa7ec5bbb63e35b2f385c5b1e81915af9d14a5ae63bb05ad0b71b
  | 7, 10 => 0x705a60a2703e3a6a703d20ac6feafa706f0d31046e94f23d6e93a4626e7d88a06e57fb536e3ddf2d6e295eb96de78ef06dd475796da1d0876d5cf94d6d069cc06cf638bd6cf2b7d16cf2899a6cec92016ce793366cae71b66c5f0b096c218b996bf1dd566b9178b06b828e3b6b7f01cc6b40a50a6b34f9f16b1e4e316b12ba756b0090816af45aa56a5d6d8d6a5ce90c69fc764669bbe926696735356931d89668c9207468afb55267f8662167b06867675cdf6967506bad6747949567429e44670e1cb86706b16a66e9484066e2dce066c92d0466b815de662d4d646620dbfc6602c52a66028f3c65a3f96a6570d9876566451d6548fcf36526cf0a651e8881
  | 7, 11 => 0x7b2246947b205a2c7ae2c92f7a9af9cf7a8977857a6cb7da7a5ba0b47a33cbf279f31e1879decae479bc33b479269ed078af36c178ab144578975718788830f178804a33786ac26e785591a8784cd02877fcaf7477f5cd5477e914aa77d7ebe6776d562d775abe1277311d347708e95a76f2570576bc47ef76963864768628ac763c333675ae762f75997a10758401bd7567283f754e146e751f57d874ffc07c74c34c0c744c28c0743ee0ce73a2ad4573904949737b8eb17372886073405c567318b350730c334172fb49e772b1571272562a0c722e46e5721d0e8e721be5d971f0a60171ee1d6671809d01713c407e713b168570bbaed670abd6ca708c04e0
  | 7, 12 => 0x84b01284848f9194847892e4845f39ac845e76be84554d61840328a08400712083bdb7d783bb23a983af0ef98395fa12836a57f88327345183134f6282cf09478293aa7e828287ca82649a2081bd6e2381a40185817b5ce48142ead88141899c81141d2981123de180e6c36080b062338090e31c807072c8806297bd804ad9dd8028538a7fa386e27f6a15a97f6643967f0d5c5f7eedf7c97ebd748f7eb5b3787ea358697e836c017e7679057e70ae527e0913087dd0fff87dbea5f77dadb6747d7f39fa7d746d6d7d6c15fc7d13eaf27d0d2faf7cff4c067caee35a7c8e66227c4e2c1e7c4de4f57c09507f7bf4613e7bd4fcb57b6994847b3f20127b35e331
  | 7, 13 => 0x903084ac8fd9e90b8fd08eb88f6d02cd8f5a87fa8f5371058f4736618f0e14ce8ebddac68ebb329b8e999fa78e756af48e51afca8dc931fe8d5fb02d8d44168d8d32f1478d289ce68d2739828d20592c8cb4192a8bee0bd78bbe78ee8ac96ee18a99bfb08a5f09208a420c138a36db318a11354f89fc154189f3052f898c180c8973e9a48914ae4d8907695388de689b88dc4f8288d4e9c9888803d68879d7fe883da61f8822531b880cee8687ef607b87e2a9a887b83536879f7bf18799327c875cc5a7875bf53f875bae168746381b868ac88b8687d5498654e1e8861c2e0f8612f9bc86035a9985c8c0fd85b558cd85ad787d856969d5852758b684b54a5f
  | 7, 14 => 0x9abc16a09a76712c9a74c3bf9a5d01ff9a552cae9a4b8e649a383f6a9a1ae87b99f0740999d39a8b99890587994f0535993a6305991a769d9907b8ee98d1323598935c5e987b95bc984822e4983e43a2983c5c47981dae72981c1dba9810e8aa97ee91d1979656a2974ec9019709c67596ffd3bf96b6da3896908a209672941d95f1b6089575994b95738f3a9564ff67950e8f5a94f202d494d70d1d94d02aed9441725a93cbe0d2937bc7e493455bfa9334d6a19329b46892addc809254013c9248a43491e919b991d10b0191c827d091abe7fd919a97cf91945fd991748ace9162ab09914badec914695639110daea90fb7e4b90faa97290f0952e9063591e
  | 7, 15 => 0xa458f83ba44f2b4aa40160d4a3f43a8ba3e62296a3c6529da3b43106a3262b90a30fcab5a302407da2d4b0bba2c9a55ca279b444a1d88848a1c4a359a1bba7cca1805d3ea17419bfa14e09a6a0f7dba7a0c3fe9ba0ba5741a06a69f0a03607f49fd19a899f73db939f7181e09f5aee8e9f4f3b7b9f3b1ca49f2dd7079f1e984e9ef5815a9eed522e9ee33ce79ecfa8da9ead82819e9a6f8f9e5a14da9e522e459e3c8ef89e176ecb9e103f359e0341399dd8ccc79d4c36309d1992669cbc98229ca0039b9c96a6b49c8253ef9c5450049c2439539c1b8ba89c1724929c1267809be130f59bd8e9f99bab27c59b92527f9b7673659b680f909b0e22cd9aff38ec
  | 7, 16 => 0xad6fa7bbad49e388ad166f31acdaee41ac9d4b7eac82173dac65e7a8ac5bd2c7ac564c50ac2d1129ac2c6002ac124d99ac05a4c8abbc4773aba21d90aba17a17ab739c09ab5dfb1eab40f1f2ab392a54ab2b35feaafa63baaaa37902aa9420a4aa6fcce5aa1d5a1ca9f54c86a9b0b1b9a9998792a964a337a959d997a93de178a8fd6daca8c8c70fa8c7374ba8b2df49a8b21a30a881cff4a86f5cd3a86b4b78a8472532a82e5aaba7beda6da75ba966a75597eda7466edca736751fa71f4004a6eefa16a6d67604a6b712faa668c145a6572f44a638dc61a5f12649a59373e9a586cc79a56f79faa5577d20a53e5d47a4d55030a4d3afe8a4cde5cda45d8df3
  | 7, 17 => 0xb739b4d9b6fad843b6d16adfb6c80653b6c626e1b6a0808bb6783b91b5f54fdfb5e996d6b58e7cbeb57b861fb55bb435b54488cab5371cfab51290e2b50de9bfb50cda0bb50ca888b500b7beb4e29900b4b86120b4b2ed48b3dd09e5b3d7dd0cb3d6707ab3bfe351b33107d2b32dd002b2e6f780b2e488ceb2df2d80b2b73e45b287db5cb2789a5bb26ac372b25f9167b2115aa0b20a6775b1ea7882b1da3ee7b1a6cc0fb12eba5eb0eb5c7fb0ad722cb08b6749b07387d3affe681aafc067caafa095e0af7d8e39af7c2f46af6debc9aef18a41aecd5a69ae9c7476ae996afaae96cd4fae4ba084ae322b3fadf88a58ade460c9adcaebecadc0bf04adadf519
  | 7, 18 => 0xc18604b2c17e92afc167068bc1322c55c11e067bc1031900c0f8377fc0f11e14c0c99b53c0c41093c0ad224fc05b6139c04b1454c049af93c047c27ebfcfa4e1bfb5d86fbf9f4a40bf96f89dbf4c849dbf40bc43bf3fd4d6bf16cc31be8be309bde778f5bdbe8c31bda6d551bd816734bd67066dbd4bc386bd3de92cbd0e7074bcf52ed7bce80808bcdc24c8bcb49530bc8a20bebc5c52a1bc315068bc21c0afbbe2090bbbcf70f0bbc3745abbbb3b4dbace1b3bbac6341eba7e2584b954e260b951b987b94d929eb9470a4ab9113bbdb908a40ab8ec665fb8dfe71fb8d73c9cb8d0c4b4b89a4bd5b875425cb84bc6d0b819a5a7b7abe818b76678ceb754e947
  | 7, 19 => 0xcbaf31f0cb9fec7acb84bd7ecb82671bcb4a570dcb48cbdbcb37e1d1cb214f4fcad384d9cac3a190ca8a5dd7ca413250ca3cff01c9f7080bc9bb3a42c945605bc9172d44c8ed17fec8ca003fc8c84686c8b17495c89edef2c863d337c861f688c83e3575c825cba5c7dde41ec7d6f5bac7acca24c7929ddcc71bd204c6f73aa8c6f2a4f0c6db6c58c6ccbd27c6ac3bd8c65ac91bc639282cc6127289c5eadf37c5ce5269c5834ce7c56d8e55c56630fac55a2346c5464492c537b917c53386e3c5321e52c53154c8c5186684c4a27a40c4852277c47e3942c47709d4c465a25dc403ad38c3487105c3246cf4c2cd0c77c28f7a3bc2431598c227ec9fc1dcdf04
  | 7, 20 => 0xd46a395dd43ee6d4d43b4710d42cda16d41658ebd40d082cd3c5372bd3bf3db6d39f0defd39c51fed3984e2ad382c7acd2ba8ec5d2514c02d240b5b8d227c0c0d202a09cd1f00881d1b12bfdd1b04c1cd17678aed168923cd144a0a0d0f9b3c2d0dc7e4fd0d19668d0af28cfd06336b0d045cd86d0100f4bd008803ecfe00e55cfcce651cf7d6142cf765337cf407144cf007eb0ceb75b5dce9ae0cdce98c8f3ce860bb7ce85770ace6646dece26e691ce2061b1cd9658cacd3d5fe9cd368637cd2dcdf1cd203388cd092c9eccf20270ccf1fc32ccd5d24dccab5ddbcc9c318dcc8bc1fbcc88d239cc669e25cc478247cc3dd6abcc34ea2ccc15e770cbc5e90b
  | 7, 21 => 0xde096a95ddbba01fdd9a92e1dd777b33dd749ccbdd45e513dd3d3700dd29083cdd17d239dcae06e2dc7605b3dc71d6f2dc68b887dc3e8f5edc198727dc185a64dbb81640dbb49797dba99926db8828b0dae8fa02dade628fdaa84752da38692ada117184d9ec8cf9d9e84218d9c766add9c529f5d9a9e3e8d969bdaed9521e35d92f797bd8c02ba6d8b3a6c1d860e58bd8444f58d83a5d53d81bb023d7b762f6d7a57b10d79fc674d78c4370d786c149d7835ce7d761f70dd76134f7d74b9fccd72631afd723b091d6e6c563d66a4724d654ba97d64c5e49d624b7ebd5fe0f03d5cb5d14d5cab487d5858dc8d58069dad52267b9d5221d85d4aa0c68d4a2d4ac
  | 7, 22 => 0xe8a753b5e8439837e7f9ecdfe7c77049e7bf7392e7911db5e776c717e73c13c8e716cb7ce6c04563e668c321e65905a8e6422b07e63a5bb8e619fd63e5eb0704e5e8cc9de5d3c32de5abbc3ae5939357e592816be580e850e4d7559fe485ba91e45fc683e43dce63e4205b86e411372be3fe676ce3e840e8e3e634bee3e5fccbe3c85480e3bbf1cfe3b596d1e329c42fe2fbba84e2a5312be2a40986e2443485e243d4c0e1e899f6e1dce7c6e193a092e18e4544e0f8803fe0958d46e08e32fbe05786c3e055e3d3e02fe6a6dfc005fcdf7e4a35df75648adf358e02df281c36deea97d0deb647f1de9aaa1ede770fafde5c4386de50faa1de31f68fde2412af
  | 7, 23 => 0xf00a7f76f008d9a9effe0a6fefeb3a30efd70c9eefd50b66ef7bc3b0ef6f7f02ef63cd83ef450a90ef2bee39eefe3d26eee42dfdeeddb2bbeed31d13ee5ea42fee5d5774ee5c41c7ee199bd5ee0f2c2aee0badebedf84031edb4ffc6edb1d2a7edab5e4fed828e9eed4a3ecaed279227ed0991efecf101e3ecdbbd2aecd6a87fecb0f16ceca9b022eca30d89ec581153ec1a55b1ec0c0acfec007132ebcdba36eba6de57eba62559eba35667eb63acf4eb477ce2eb0b6a65eace742aeac73b67eab89a10ea4dbb54ea2c7e8aea0dd1fae9f30323e9dfdecfe9deb414e9d2a346e9a35f3de984d8d0e95de944e9000c28e8cc06c2e8bdf12de8b96856e8a85c02
  | 7, 24 => 0xf8d54773f880d5c3f86e9ce7f85763bff84907b6f838a23cf7fd7f57f7f624edf7f4781ff7db01daf7c4f1aef7ba4c32f7b43823f7aedcd5f7ae3510f78595cbf780c77cf766e720f6cd4f05f6c39d6ef6be1b59f6767b64f64e45d9f6371d7cf5ef30d3f5c285e8f5bdce4ff5ac4f08f5a8419df52ec368f523895df51b9b1bf50b5f9ef4f61812f4cad83af4b52652f48dc47df47c8197f44badfaf41548bef3f55c56f3e928d1f3e29ea7f3c77e48f3667e36f3667ca4f32387b5f2f19ae5f2ee2e0bf2ec0243f2c866d9f2713c5bf264f621f2536c16f25253aef23e7812f2366f09f1710cb0f0f5b7c2f0c425b5f0bb5d0ff0b3f493f0a15c78f06eead0
  | 7, 25 => 0xffe836c7ffa8cb86ff9076e3ff8e117aff68985bff0e5f39fe3e28e3fdacc1effd9c6aa0fd8d0b63fd667321fd0886c5fc792c06fc6db308fc6a6169fc67ec09fc5978d2fc09642efbec77adfbc92630fb9fd784fb84ea11fb763187fb5e3d05fb44f4a7fb3ad9bffb0291e7faecee6ffad40a08fa5e49b4fa06cc4ff9dc8960f9ceb346f9807218f92d13fef8e60afef8dae737
  | 8, 0 => 0x13b0aa691398ef5013525e1413172ba712f6841612afea601297dbf8127e084312621fea12125046120d0f3e12034bf411aa665d1134d98b10cf47f7105fae6e100673930fd78a7a0f5b4b4d0ebf39420dc84fe20d7d6c860c5d09e50c51f0e90b8bc3500b66c6c60b0609310abeb7b10ab35a530a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a2c15650a1fa6d609de22d109c00ece09362f25092d7b59090539cd072f7f9a06f8520306e1b52404c06354048b09aa0455b23903c5ab72039fa6b50335e21d030b9f2e030285c302c61e3b02b2e7c002b1b26b029f3d030207384501dbcf08019e54010163536b012c952501203cb5006724390028e6e6
  | 8, 1 => 0x26516308263c19f42629e4ba2603f20d25eb3ab625cf8ed2258b089325050bbd24b7414724582c84242898c823c3d3e622cbe4a5224ab55921fceae3213adaef211ed87820d53b2f20d44a152073dbac1f6c42e51f598dcd1f1de2f31ec5cdd51e8624621e1f0c7f1df557b81de9b2d51d6cc1251cf51ab41cb620801ca7503e1c4397801bfa5e071bcad3701b7a5e6c1b2c93f61afe2ed51ab270b81a8a871e1a80a4a91a69146e19d9378519cec22119adf713191da05119056fde18f6971718d249fc182316f117beeb92179e92531783eafc168f19c115ecdf7b15c9f8f414e4c63814d87607144d75e4143b447a13f2b34813e03d4013d5d67113b9b299
  | 8, 2 => 0x36703f89362d840b360b2631357b3705351f4ba5351f28e73517af4534fd8f9434f2412834a6bbf3348ca959346eef693415ef49340a2dc333fa8a6f3380ffa73271372f32624d2e326090e2321af59831e4c1ee316461b03158e5f730f8a76830be63352efb36e42eeb9d9e2ee480802ecb0af82e8161812e5ad0f42e33970b2de250752d9c2f0a2d5db3a82d3767d92d137bb42c75d4d22c54b4db2c07c3d52b7606152b6276682b61d0852b1fd4852adb030f2a92cbe42a4383fa2a23fcd82a134ad92a03bd0c29cf964b299e18fb292cd5a028f77bf628e43b1e28d33cda28c93b4a28501ec7283e128927dc96a0279ef9052770017727335ae826e82b01
  | 8, 3 => 0x4982a83a48c49ed04884a17c48812873485d3356484a46c948262bfc47aa8650479eb2bf4750e8494747e7a84729fcca460f732745c4a49d4553225e454ab35b453a4809451c491b451304ac44cc331244a1f912449bf73f4464ac9d44542e9c431145a4429afbc4428f55044273a13c4210a9cf41dca50e41bedf38416b83fa41579f7d4129e34b4123d2d4411db98440c24e1740bb73743fb6052e3f96d4a93f565a033f3c68383ea9d6383e8e344a3e70b6583db6d5af3d6e44253c72e43a3c47a3c83bef7fd43b772aa23b6409d33b6203c23ac240543ab903833a3de66b394fb8b4391d2efe38bf936638b59803379bce5137839df33758d8c136c21e23
  | 8, 4 => 0x5d2be6265d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c09abb45be9bf4c5bd7019d5bbbe13e5b104e755b03cc9f5abc8ed05a659f515a3189ca59e3bf54595bcad858afec955709eed656cab36256bc14ea561f193b55802c59555817c9551bf51d54faa4b65497707f5464510053af9a6d536d36bc53580fea52ffcd5b52f4ce4052c74340528778155259d3f65214412e51e8ca4851b693ab5193eedc5148bef54fd860234fb656414f8361d94f3dc68f4f23b3f54ef8d9b44ee79c974ea4dd984d8b8bdc4d4d1ae64d2c78994c976bcf4c197ce34beff0934bda97b44bc1e32f4bb054c54ba432784b7de2204b5668024ad6c4c94a80849f49d14abc
  | 8, 5 => 0x6c7230226c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6af34b896aad1ab56a9e979869f7689d69f4777369a020e96990f250698745fb694327da6905f1de68cac95767c38335679d2e7c66a83bea66a00faf668492776633c4bb65c297b665ac0cb865a3f96a655ad6176548fcf3648b31c763ce40ab63794d07632f3cb562e151656256236e6252acaa623d59bb61cbcfb861c4ca0961aab76f619d587e6176ff9361437d3a612176f460de9ed75ffebdc45fe8db155fdbcaf95faa0f485f42f66a5ee1b02f5ed814615ec4e5225e7a70745e76f40d5e46c38d5e2929975e10b92b5df314645d7a22bc
  | 8, 6 => 0x7e22d36f7dbe67387cc8d37b7caee35a7bf5a68f7be7163e7be224367be06ce07bc5fc4b7ba151157b71e4607b6994847b4f81ea7b0410d47adff66a7a915ed17a8977857a72d5957a4a86af79fcbc3979eed83c79eac4a479925e63796de2c77947844078bbf1df78684b4e781bbe8877b1e1af7761408c770394487656ba3b75d9148e75ae762f75a33844751a8a697433b9e77432ac4a74202eff73f2d57473effae773d6544573c806ee739aba4d731551ac723112c2712eded371246430709007b3702538916f7703606efb5b9c6ecbe70b6e9f6f316e6019a66e2fbe2a6def1a866ddf9bf86ddf391b6dc9ac696d7021b16d58edfc6ccba2d86c9dac1a
  | 8, 7 => 0x9016997d8ff294fe8fd5b8278f7e85b78f0d1f5a8e51afca8d9263128d8d8c8c8d7050208d3fc2168d217f1f8cf9d90f8cf5db518ca08ee28c2c63ac8bfe1f158bf9ac1f8bd5dd3d8b313f378af104c38abc432d8a59084f8a31c0758a2c30a989bf6639891d8b73890870db88d6de54887fc317887d9a7e878f7c00873abcfc873a7812869920c3867a87588679d8ee863e8dca862c0e788612f9bc84c7ef06848e733984554d6183cb0ce18379858d8335bccb82912c5381825f16815e91d7814eb24380bf2f2980761e00805cdfa18059a2528028538a7fc58d287faddb687f4e6f717f2f86cc7ee8f9c37e66cd0b7e64327c7e439ce07e29b6107e29734e
  | 8, 8 => 0xa2bcd0bba2856c09a22ad984a1b7ccb9a1227608a0996627a0580e3aa01ea3699fe86e8d9fdffdca9f7083209e80c2f39e57715f9ddc40279d7dd3be9d74f3089d5b9bb69d5b548d9d4e86f59d4346a79d1eedb49cf57c319c8471599c702a6a9c5450049b2729919ac5a49b9a74c3bf9a6434249a24df759a1ae87b99f3538199eba47299d191d8999d40fd99563c299953801d98a02c339856c76d980b978697a08bf0973ed5bb971d1063971b78fa971576b396bfd52d969dce76960e6f809570bdbb9462b9ff943c37c09430861d93ef512a936e5d7d9292db5692586433924c0e4492271bc392251e76916cbbed913ca0a890bb5efa9089b001904481bd
  | 8, 9 => 0xb89cf869b88be143b7f3667ab777c4cfb7304f88b6e81122b6d8d75bb6b9fdb8b6b87180b68da774b54ee1f2b4c678f3b3a73663b38388a0b36f1e86b34acaf8b3491b5db3294770b2eae545b2de2e72b2716118b270e6dfb1e4d48fb1b9b89cb1aaea36b1835a13b12b8a76b0ba412eb07988ffafe6373aafb0dd90ae97cbcaad8f2f48ac857047ac0707d9abd1ae2fabb93d63aba938e9aba72f48ab8d39dcaaab0016aa913bfaaa8f5ebaaa83b7faaa57ed2baa2928b5a9fe99aea9167427a8836763a7451c10a7325707a707e295a6cad64ca6c36e48a69ea38aa641cd3da6132c8fa53e5d47a5131d6fa4c972f6a45d8df3a3bc95ada3a5a005a2dc573e
  | 8, 10 => 0xcb510693cb4a5d35cb0bf4d2cb078035caada87dcaa8a944ca6f605dca247a61c9d64155c9a9074bc95ae30ec954b4f9c93813c2c92832a7c8ca003fc8056c20c78ef939c74fc98cc749d4ecc712a95cc705df31c6baaf4ac5abd254c57678aac520b378c50d2899c4c3a943c4852277c397ce49c37a77fbc35c2706c31a71ffc2f82f95c29e68eec28f7a3bc25b793ec24a4dcbc22f99e2c2054b3fc1c7c6d9c1162fb5c0ded9e4c0b1d38bc01f313fbea0b357be91cc00be9151c1be3cff8dbdbc371ebda79e73bceb6dddbca76cc7bc61b383bb314856ba84f501ba7e6cadba7e2584ba5dd02cba193071b9b6b765b9a9397fb94a71c2b917cd8fb8a6039a
  | 8, 11 => 0xdeea97d0ded08536dec9a6b6de2301cddd924453dd836026dd2676c2dcdb46dbdba8f6f6db9cc1d4db34880bda67937eda117184d980a4dad92f797bd909a4cbd8bf007fd76b586dd7575791d744e4e4d702bf77d64c5e49d6324223d6069045d5e16ecbd56a2110d553ab03d54dbb4ed54d50f2d4f48d21d4e71ac7d4a2d4acd4950c5cd4555e61d4029aa7d3dcceafd3c2bc15d3261dd9d303e22ad2ef3c3dd2e7ae7fd271b2e9d220727dd1bae1c4d170931fd134612bd0a58c92d08ef8b3cfe6e6c3cfa4cb5dcf7e006acf3c511ccf2a06eacee4c0d7cecdbb2dce21b05acdfdc547cd8669b3cd75390ecd3d5fe9cd1d64afcc498e70cb9ed109cb56f0a8
  | 8, 12 => 0xf2d80fa1f2b86089f28e22a6f2301733f1b3c92ff19e7e90f1714c2bf16dda4df1585dc2f1551f9cf0fd7c3cf0fa02bdf0c94cbff07ed1b1f06e3af4f02010b5f00a7f76efd70c9eefac982cef56e089ef463ff4eeddb2bbee5c5056ee43f5cfed235708ec628b55ec49cb77ec02065ceb9a0147eb6e52dfe9ece1f0e9c11186e9b0e5b2e955a311e8083267e7b46f4be7ab06f8e7a23e5ee6e25abfe6c9add1e6b6c017e6666fb2e646e807e60659a2e59728e6e591dc4ae548998ee5439b84e4fa4eb6e4ee52bee4491768e3e7eb29e3db6be9e0ad28e6dffc3c88dff6d8e6dfdbee33dfae7212df7e4a35df6958f2df632782df333469df3041e7df281c36
  | 8, 13 => 0xffa59132ff11ddb5fea82cddfe1aa226fe02d276fde618fefd7c02acfcfd74c7fc481500fbec77adfbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfab5154afa3b72c5f9eda84ff891dd94f8213c27f7e6fda7f7e6f7f4f7c4f1aef7705476f6e3b16bf5fca222f5d284e5f589f083f52ca743f4ea3e47f4e5aef1f4a87c20f45aea18f43ab31cf425906ef412b20ef39a63bc
  | 9, 0 => 0xfbec77adf7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb34acaf8ac905a35aa83b7faa11191f4904481bd867a875885e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e5c19f3644d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffaa00000000000000000000cccccccccc88cc880000000000000000fcfcfcccfcfcfcccf000f000f000f000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00fcfcfcccfcfcfcccf0f0f000f0f0f000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff00000000000000000000
  | 0, 1 => 0xffcc0000ffcc0000ffcc0000ffcc0000ffffccccffffcccc0000000000000000ffff0000ffff0000ffff0000ffff0000ffffffffaaaaaaaaff00ff00aa00aa00ccccccccccccccccccccccccccccccccff00ff00ff00ff000000000000000000cccccccccccccccc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 2 => 0xffff0000aaaa00000000000000000000ffffffffaaaa0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000
  | 0, 3 => 0xffffffffffffffff0000000000000000ffaaffaaffaaffaaffaaffaaffaaffaaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a05555555555555555555555555555555500000000ffffffff00000000fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000
  | 0, 4 => 0xff00ff00ff00ff00ff00ff00ff00ffaaaa0000aaaa000000000000000000000000ffff0000ffffffffffffffffffffaaaaffffaaaaffff0000000000000000f0f0f000f0f0f000f000f000f000f00000000000aaaaaaaa00000000aaaaaaaaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0cccccccccc88cc88cccccccccc88cc88
  | 0, 5 => 0xff00ff00aa00aa00ff00ff00aa00aa00ff00f000ff00f000f000f000f000f000ffff0000aaaa0000ffff0000aaaa0000ffffffffffffaaaa0000000000000000ffffffffffaaaaaa0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffaa0000ffaa0000ffaa0000ffaa0000ffccccccffccccccff000000ff000000
  | 0, 6 => 0xcccccccccccccccccccc0000cccc0000fffffffff0f0f0f00000000000000000ff00ff0000ff00ffff00ff0000ff00ffaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffff00000000f000f00000000000ffffffffaaaaaaaa0000000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffff0000ffaa0000ffff0000ffaa0000
  | 0, 7 => 0xffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000fcfcccccfcfcccccf0f00000f0f00000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffffccccccccccccffffcccccccccccccccccccc88888888cccccccc88888888f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffaaffaa0000000000000000
  | 0, 8 => 0xaa00aa00aa00aa00aa00aa00aa00aaaaaaffffaaaaffffaaaaffffaaaaffffffffffff00000000f0f0f0f000000000aaaa0000aaaa0000aaaa0000aaaa00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffaa00000000000000000000ccccccccccccccccc0c00000c0c00000aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 0, 9 => 0xaaaa0000aaaa0000ffffffffffffffffffffcccccccccccc0000000000000000ffff0000ffff0000f0f00000f0f00000f0f0f0f0f0f0f0f00000000000000000ffff0000ffff00000000ffff0000ffffffffff00ffaaff00ffffff00ffaaff00ff000000ff000000ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 10 => 0xffffffffffaaffaaff00ff00ff00ff00cccccccccccccccc00000000ccccccccaaaaaaaaaaaaaaaaaaaaaaaa00000000fcfc0000fcfc0000fcfc0000fcfc00000000ffff0000ffff0000ffff0000ffffff00ff00ff000000ff00ff0000000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaf0f0f000f0f0f000f0f0f000f0f0f000
  | 0, 11 => 0xfff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffff0000ffaa0000aaaa0000aaaa00000000000000550055fffffffffffffffffff0f0f0fff0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa0000000000000000
  | 0, 12 => 0xfcfccccca8a88888fcfccccca8a88888ffffffffff000000ffffffff00000000ffaaffaa00000000ffaaffaa00000000f0f0f0f0f0f00000f0f0f0f000000000cccccccccccc0000cccc0000cccc0000ffffffffaaaaaaaaffffffff00000000f0f0f0f0a0a0a0a0f0f0f0f000000000cccccccc88888888cccccccc00000000
  | 0, 13 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000ffffffff00000000ff00ff0000000000aaaaffffaaaaffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00aa00ff00ff00ff00aa0000550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaa00000000ffffffffffffffff00000000
  | 0, 14 => 0xaaaaaa00aaaaaa00aa00aa00aa00aa00ffff0000ffaa0000ffaa0000ffaa0000333333333333333333333333333333330000ffffffff00000000ffffffff0000ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffff0000cccc0000ffff0000cccc0000ffff0000ffff0000ffff0000aaaa0000ff00f000ff00f000ff00f000ff00f000
  | 0, 15 => 0xffaaff00ffaaff00ff00ff00ff00ff00ffffffffff00ff0000000000000000000000000000000000ffffffffffffffffffaaffaaffaaffaa0000000000000000ffaaffaaffaaffaaff00ff00ff00ff00ffffccccccccccccffff000000000000ccccccccccccccccc000c000c000c000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
  | 1, 0 => 0xfcccfcccfcccfccc00000000000000000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fffffff00aaaaaa00ffffff00aaaaaa0055550000555500005555000055550000ffffffffffaaff000000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ff00
  | 1, 1 => 0xffff0000ffaa0000ffff0000aaaa0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffccccccffcccccc0000000000000000ffffffffaaaa0000aaaa0000aaaa0000ffffffffaaaaaaaaffff0000aaaa0000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
  | 1, 2 => 0xffff0000ffaa0000ffff0000ff00000055555555555555550000000000000000ffffff00ffffff00ff00ff00ff00ff00ff000000ff0000000000000000000000ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ff00ff0000ff00ff00ff00ffcccccccc888888880000000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 1, 3 => 0xff00ff00ff00ff00f000f000f000f000f0f0f0f0a0a00000f0f0f0f0a0a00000cccccccc88880000cccccccc88880000ffffffffffff0000ffffffff00000000ffff0000000000000000000000000000aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0ffff0000ffaa0000ff000000ff000000ffff0000ffff0000ff000000ff000000
  | 1, 4 => 0xffff0055ffff0000ffff0055ffffffffffffffaaffaaffffffff00000000cccccccccccccccccccc000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fcccccccccccc00000000000000000000fcccfcccfcccfcccf000f000f000f00055550000555500000000000000000000
  | 1, 5 => 0x55555555ffffffffffffffffffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafaaaaaaaaafafafafaaaaaaaaafcfcccccfcfccccc0000000000000000cccccccccccccccccc000000cc000000ffffffff0000000000000000ffffffffffaa0000ffaa00000000000000000000ffffffffaaaa0000ffffffffaaaa0000
  | 1, 6 => 0xffff0000ffffffff0000ffff0000ccccccccc8c8c8c8ccccccccc8c8c8c8ffffffffffaa0000ffffffffffaa0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f00000f0f000000000000000000000ffaaffaaffaaffaaffaaffaa00000000aaaaaaaaaaaa0000aaaaaaaa00000000ff0000ffff0000ffff0000ffff0000ff
  | 1, 7 => 0xf0f0f0f0f0f0f0f0f000f000f000f000ff00ff00ff00ff00ff00ff00aa00aa00ffffffffaaaa00000000000000000000faaafaaafaaafaaafaaafaaafaaafaaaffffffff00000000ffaaffaa0000000000000000555555550000000055555555ffff0000ffff0000aaaa0000aaaa0000ffff0000ffaa0000ffff000000000000
  | 1, 8 => 0xcccccccccccccccccccccccc00000000ffff0000ffff0000ffffffffffffffffffffffffccccccccffffffffccccccccffffcccc00000000ffffcccc00000000fcfcccccfcfcccccfcfcccccfcfcccccffff0000ffff0000ffff5555ffff5555fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000
  | 1, 9 => 0x33333333333333332222222222222222aaaa0000aaaa0000ffff0000ffff0000fafafafaaaaaaaaa000000000000000033333333333333330000000000000000cccccccccccccccccc00cc00cc00cc000000ffff0000ffff0000000000000000ffffffffffffffffffff0000ffff0000cccccccccccccccc8888888888888888
  | 1, 10 => 0xccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaaffffffffffff0000ffffffffffff0000ccccccccccccccccffffffffffffffff33333333333300003333333333330000ffffffffffffffffff00ff00ff00ff00fffffafaaaaaaaaafffffafaaaaaaaaa000000000000ffffffffffffffffffff
  | 1, 11 => 0xff0fff0fff00ff00ff0fff0fff00ff00ffffffffffffffffaaaaaaaaaaaaaaaaccccccccccccccccccccccccffffffffaaaaffffaaaaffff0000ffff0000ffffcccccccc888888888888888888888888ffccccccffccccccffccccccffccccccffaaffaaffaaffaacc88cc88cc88cc88aaaa0000aaaa0000aaaaaaaaaaaaaaaa
  | 1, 12 => 0xfcccfcccfcccfcccfcccfcccfcccfccc8888cccc8888cccc8888cccc8888ccccffff0000ffff0000cccc0000cccc0000aaaaaaaaaaaaaaaa8888888888888888ffffccccffffccccffffccccffffccccffffffffffffffff000000000000fffffffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000
  | 1, 13 => 0xffffffcc00000000ffffffcc00000000ffffffffffffffff0000ffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5cccccccccccc0000cccccccccccc0000faaaf000faaaf000faaaf000faaaf000ffff0000ffff0000ffffffffffff0000
  | 1, 14 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0fffffffffffff0f00000000000000000ffffffffaaaaaaaaffaaffaaaaaaaaaaffff0000ffff000000000000ffff0000ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 1, 15 => 0xffffccccfcfcccccffffccccfcfcccccf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a00000ffff5555ffff0000ffff5555fffffcfcfcfca8a8a8a8fcfcfcfca8a8a8a8ffffccccffccccccffffccccffccccccffff0000aaaa0000ffff000000000000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000000000ffffffffffffffffffffffff
  | 2, 0 => 0xaaaaaaaaaaaaaaaaffffffffaaaaaaaa03330333033303330333033303330333f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa00000000000000000000333300003333ffffffffffffffffffaaffaaaaaaaaaaff00ff0000000000ffffffff00000000ffffff0000000000
  | 2, 1 => 0xccccccccddddddddccccccccddddddddaaaa8888aaaa8888aaaa8888aaaa888855554444555544445555444455554444ffff0000ffff0000ff00000000000000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffaaffaaffaaffaaffffffffffffffffcccccccccccc8888cccccccccccc8888
  | 2, 2 => 0xaaaa0000aaaa0000888800008888000033333333333333333030303030303030f000f000ff00ff00f000f000ff00ff00ddddccccddddccccddddccccddddccccfaaafaaafaaafaaa000000000000000005050505555555550505050555555555ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000
  | 2, 3 => 0xaaaa0000aaaa0000aa000000aa00000055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaafaaafaaafaaafaaaf000f000f000f000aaaa8888aaaa88880000000000000000ffffff00ffffff00ffffff00ffffff00ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff
  | 2, 4 => 0xffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffff00550055005500555555555555555555fca8fca8fca8fca8fca8fca8fca8fca8ccccccccccccccccfcfcfcfcfcfcfcfcffffffff00000000aaaaaaaa00000000aaaaaaaaaaaaaaaa0000aaaa0000aaaa00333333003333330033333300333333
  | 2, 5 => 0xffffaaaaffffaaaa0000000000000000cccccccccccc0000cccccccc00000000ff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaaaaaf0f0f0f0a0a0a0a00f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc00000000ffccffccffccffccffccffccffccffcc00ff00f000ff00f000ff00f000ff00f0
  | 2, 6 => 0xf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffffffff00aa00aaffffffff00aa00aaffffffaaaaaaaaaaffffffaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 2, 7 => 0xaaaa0000aaaa0000aaaa000000000000ffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaffff0000aaaa0000aaaa0000aaaa0000ffaaff00aaaa0000ffaaff00aaaa0000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffff0000ffff0000fcfc0000fcfc000000000000555555555555555555555555
  | 2, 8 => 0xffaa0000ffaa0000ff000000ff000000ff00ff00ff55ff55ff00ff00ff55ff55fffffffffffffffff0f00000f0f0000000aa00aa00aa00aa00000000000000000000ffff0000ffff3333ffff3333ffffa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa00555555005555550055555500555555ffff0000ffff0000ffff0000f0f00000
  | 2, 9 => 0xff00ff00aa00aa00ff00ff00aa00aaffffaaaaffffaaaaffffaaaaffffaaaaff55ff55ff55ff55ff00ff00ff00ff00aaaaaaaaaaaaaaaaffffaaaaffffaaaa0000ffff0000ffff0000aaaa0000aaaaffff0000ffff0000ffff0000cccc0000aaaa8888aaaa88888888888888888888aaaaafafaaaaafafaaaaafafaaaaafaf
  | 2, 10 => 0xf000f000f0f0f0f0f000f000f0f0f0f0ffffeeeeffffeeee0000000000000000ffccccccffccccccccccccccccccccccffaaff00ffaaff000000000000000000ffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffff00ffffff00ffff0000ffff0000f0f0000000000000
  | 2, 11 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affaaffaaffaa0000ffaaffaaffaa000055555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaffffffffffaaffaaaaaaaaaaaaaaaaaaffffffff00000000ffccffcc00000000
  | 2, 12 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00ffff0000ffff0000fffff0f0fffff0f0aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff
  | 2, 13 => 0xffffccccffffccccffffffffaaaaaaaacccccccc88888888ffffff00ffffff00000000000000000055555555555500005555555555550000cccccccccccccccccccccccc8888888800000f0f00000f0f00000f0f00000f0fffffaaaaaaaaaaaaffff000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 2, 14 => 0xf0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffffffffffff00ff0000000000ffaaffaaaaaaaaaa000000000000000033333333333333333300330033003300ffffffffffaaffaaffffffffaaaaaaaa000033333333333300003333333333330000ffff0000ffff5555ffff5555ffff33333333333333333333000033330000
  | 2, 15 => 0xffffffccffffffcc0000000000000000ffaa0000ffaa0000aaaa0000aaaa00000000000000000000ffff0000ffff0000ffffffffffaaff00ffffffffffaaff00ffff0000ffff0000f0000000f0000000ffffffffaaaaffffffffffffaaaaffffffffffaaffaaffaaffffffaaffaaffaaccccccccfcfcfcfcccccccccfcfcfcfc
  | 3, 0 => 0xffff0000ffff0000ffff0f0fffff0f0fa8a88888a8a88888a8a88888a8a88888ffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffff00000000ffff00000000000000000000ffffffff0f0f0f0fffffffff005500ff005500ff005500ff005500ff
  | 3, 1 => 0xffff0000ffff0000ffff0000ffffffff0000000000000000ffffffff00000000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333aaaaaaaaaaaaaaaafafafafafafafafaffff0000ffff0000ffaa0000ffaa000000000000ffaaffaa00000000ffaaffaaffffcccccccccccccccccccccccccccc
  | 3, 2 => 0x5500550055005500ff00ff00ff00ffffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaffffffffffaaffaaffaaffaaffaaffaa0000ffff0000ffff0000ffffffffffffffff0000ffff0000eeee0000eeee0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffaaaaaaaaeeeeeeeeaaaaaaaa
  | 3, 3 => 0xaaaaaaaa000000000000000000000000ffffffff00000000f0f0f0f0cccccccccccccccccc88cc88cc88cc8800000000ffffffff00000000ff00ff000055000000550000005500000055000000550055005500550000000000000000ffffffffffaaaaaaffffffffffaaaaaa0055ffff0055ffff0055ffff0055ffff
  | 3, 4 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aaaaafafaaaaafafaaaaafafaaaaafafa00000000005500550000000000550055ffffccccaaaa8888ffffccccaaaa8888ffffffffffffffff00000000fffffffffefefefeaaaaaaaafefefefeaaaaaaaaffffffff00000000fffff0f000000000fcfcccccfcfccccccccccccccccccccc
  | 3, 5 => 0xffffffffff000000ffffffffff000000ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a00055005500550055ffffffffffffffffffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffaaaaffaaaaaaffffaaaaffaaaaaaffffffffffff0000ffff0000ffff0000f0f0f0f0fff0fff0f0f0f0f0fff0fff000000000555555550000000000000000
  | 3, 6 => 0xccccccccccccccccffccffccffccffcc000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaa00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0ffaaffaaffaaffaaf0a0f0a0f0a0f0a0aaaaffffaaaaaaaaaaaaffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a0
  | 3, 7 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaafffffffffffffffff000f000f000f000f0a0f000f0a0f000f0a0f000f0a0f000ccccccccccccccccddddddddddddddddffffffffffffffffffaaffaaffaaffaaffffffff55550000ffffffff555500005555555555555555505050505050505000000000555500000000000055550000
  | 3, 8 => 0xffaaff00ffaaff00aaaa0000aaaa0000ff00ff00ffaaffaaff00ff00ffaaffaacccccccccccccccc0000cccc0000ccccffaa0000aaaa0000ffaa0000aaaa0000ffffffffcccccccc0000000000000000ffffffff00000000ffffffff00ff00ff03033333030333330303333303033333cccccccccccccccccfcfcfcfcfcfcfcf
  | 3, 9 => 0xff00ff00ff00ff00ff00ff00ffffffff88888888aaaaaaaa88888888aaaaaaaaffffffff00000000fafafafa00000000fffffffffafafafafffffffffafafafaffaaaaaaffaaaaaaff000000ff000000fffffffffaaafaaafffffffffaaafaaaff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 3, 10 => 0xffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc0000000000005555555555550000555555555555ffffaaaa00000000ffffaaaa0000000005550555055505550555055505550555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbfffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 3, 11 => 0xff00ff00ff00ff00ff0fff0fff0fff0f5555555555555555555555550000000000550055555555550055005555555555ff55ff00ff55ff00ff55ff00ff55ff00fafafafa00000000fafafafa00000000aaaa0000aaaaaaaaaaaa0000aaaaaaaa000000005555555500000000ffffffff000000005555ffff000000005555ffff
  | 3, 12 => 0xffffffff55555555ffffffff0000000033333333222222223333333322222222ffffffffffffff000000000000000000ffffffffaaaaaaaaffffaaaaaaaaaaaaccccccccccccffffccccccccccccffffffffffff00000000ffffffff0f0f0f0fffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 3, 13 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffff555550505555505055555050555550505454545454545454545454545454545433333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff0000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0faaaaaaaaaaaa00000000000000000000
  | 3, 14 => 0xfffffffffff0fff0fffffffffff0fff00000000000ff00ff0000000000ff00ffffff0000ff000000ffff0000ff000000fffff0f0fffff0f00000000000000000abababababababababababababababab0000ffff0000ffff00ffffff00fffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0
  | 3, 15 => 0xffccffccffccffcc000000000000000000ff00ff00ff00ff00ff00ff00000000ffaaffaaffaaffaaffaa0000ffaa00000000ffffffffffff0000ffffffffffffffaacc88ffaacc88ffaacc88ffaacc880000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 4, 0 => 0xf0a0f0a0f0a0f0a0f000f000f000f0000000ffff0000ffff0000cccc0000ccccaa00aa00aaaaaaaaaa00aa00aaaaaaaafafaf0f0aaaa0000fafaf0f0aaaa0000ffffffffffffcccc0000000000000000ffffffffffffaaaaffffffffffffaaaaffff0000ffff0000fafa0000fafa00000000ffff0000ffff0000ffff00000000
  | 4, 1 => 0xfffffffffffffffff0f0f0f00000000000000000ffffffff00ff00ffffffffff0000000000000000ffffffffffff0000fafafafafafafafafafafafafafafafaffffffffffffffff0000333300003333ffaaaaaaffaaaaaa0000000000000000faaa0000faaa0000faaa0000faaa0000aaaaaaaaaaaaaaaa00000000aaaaaaaa
  | 4, 2 => 0xff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00fafa0000aaaa0000fafa0000aaaa0000fafafafaaaaaaaaaf0f0f0f000000000aaaa0000aaaa0000a0a00000a0a00000ffffffff00550055ffffffff00550055ffffffffff00ff00ffffffff00000000ffffffffffaaffaaffffffffff00ff00
  | 4, 3 => 0xff00ff00ff00ff00f000f000f000f0fffffcfcfffffcfc0000000000000000ffffffff00000000ffffffffffffffffaaaabbbbaaaabbbbaaaabbbbaaaabbbbccccccccffccffccccccccccffccffcc000000000000ffff000000000000ffff5555555555555555555500005555000055555500555555005555550055555500
  | 4, 4 => 0x5555555555555555ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffc00ff00ff0000000000ff00ff0000000000003333000033330000333300003333ccccccccffffffffccccccccffffffff
  | 4, 5 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccffffccccccccccccccccccccfffff000fffff000fffff000fffff000ffffffffccccccccccccccccccccccccaaaaaaaaffffffffaaaaaaaaffffffff0f0f0f0f000000000f0f0f0f00000000ffffffffffffffffcccccccccccccccc
  | 4, 6 => 0xfefefefefefefefefefefefefefefefefffffffffffffffffafafafafafafafaffffffffffccffccffffffffffccffcc00ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeefffafffafffafffafffafffafffafffa00000000333333330000000033333333
  | 4, 7 => 0xffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfccccccccc0303030303030303030303030303030300000000000000003333333333333333ccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505
  | 4, 8 => 0xfafa0000fafa0000fafa0000fafa0000ffffffff00000000cccccccc000000000f0f00000f0f00000f0f00000f0f000000330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f000000000000000000ff000000ff000000ff000000ff0000fffff0f0ffff0000fffff0f0ffff0000
  | 4, 9 => 0xfffffffff000f000fffffffff000f00000005555000055550000555500005555fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000
  | 4, 10 => 0xfffffff0fffffff0fffffff0fffffff0fcfcfcfcfcfcfcfcccccccccccccccccfffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccfafafafafafafafa0000000000000000ffffff00ffffff00ffff0000ffff0000
  | 4, 11 => 0xffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00fafafafafafafafaaaaaaaaaaaaaaaaa
  | 4, 12 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaafffff0f0f0f0f0f0fffff0f0f0f0f0f0ffccffccccccccccffccffccccccccccfffffffffcfcfcfcfffffffffcfcfcfc
  | 4, 13 => 0xffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10030200702540400c0801c065010030140100140400c02004005
  | 6, 0, 0 => 0x400c28020010018000100809c0002426600025010030200b0918000100308c01000096000030201b088000258000100d00c210801f600004078030740002580000c080701b0000960000400c1a0040002580006403060010000960000400c0800017025800058030200b04c006000150500802c0104d800048110200b0041060000403c03020010398000100d0300802c0a6
  | 6, 0, 1 => 0x2a01003020370018000200109c1b000096000030600b00436001800034350200b0041f60001e00c0806c000258000100302034000096000030203302c01001800010030200b00024600025010030200b0c98000100302031000096000040c02f0200b07d800010080b801000096000040b4030200b0b18000100d00c0802c2b6000250a80400c080258000102900c08000096
  | 6, 0, 2 => 0x25010030201c025800010031104300009600004034030200b109800010030200b0e00060000400c081000002580001003020410040060000400c080dc400018000fc3e020010000960000400c0802c32001800010030e40b0c80060000400c080f401001800010030203c000096000040ec03020010418000100d00c210e81f60002a010030e4000258000100d0bc0802c386
  | 6, 0, 3 => 0x400c0808800025800010520200100009600004144030200002580001003140010000960004f010030200b0018000100302001138006000040340302c430e180000c451340b0044c60000400c0802c0112d800010030203707000600004128490200b07d8000100312001000096000040202711c000258000100302046000096000040c00302c4307d80000c0811401000096
  | 6, 0, 4 => 0xd00c5c02c0107d800010030200b16c1f600004078030203700180016804034030200b60000400c59004000258000100809c00024586000040ec2900c0807d8000103000c1d02c1f6000250100800427025800010140200100009600004034570200b02980000c080041b1580060000d0500802c5504d80001003150080040e60000400c0802c530e18000940407803020096
  | 6, 0, 5 => 0x6600c08004000258000346500c0802c3860003000c0802c1b07d80001003190010000960fc0400c0811000025c0001003020630040060000403403020380258000100d00c080e0066000030204406c000258001880400c0800009600004034031846007d8000105f178010000960000402037004270018000100d00c1d02c3860000417403020000258000103000c0807c096
  | 6, 0, 6 => 0x520200b004130018001b40400c0800009600004034390e82707d800010031bc010000960000400c081540002580000c4802c0104c0060000400c43000090998001b80802c010000a60000d00c0802c1b0e18001b425010030200960000400c081b0000258000102d1ac0802c1f60000400c081a8000258001a40400c0800009600068034030200b0058000100d00c670201f6
  | 6, 0, 7 => 0x400c081dc00025800048031bc0b0041060000400c08004560018000100802c270c8006000041d8030200b07d8000a804020270000960000400c081d43200180000c0802c011d01f6000030044306c000258000500802c0104c00600004034731780b07d8000107200c080040e6000040c0030200b0e18000107100c0802c326000041c008004000258000102d00c08000096
  | 6, 0, 8 => 0x40c0030200b07d8000108002001000096000041fc03020000258000103000c3902c1f6000030201b0000909980000c6402c0104c0060000400c080dc440018000f80802c011f80060007d0100d00c390e9800034031b80802c7c6000041ec03020000258000107a00c080040060000400c081e401001800188030200b04c0060000403403020780398000940400c08110096
  | 6, 0, 9 => 0x400c080040021d8000100310c0002458600004034030e88607d800010851240802c1f600004034030840b0e18000940400c0110c0960000400c08210000258000100d00c0802c386000040c0030840b07d8000100d00c3902c38600004034030200b20d800010032080b0041f60008100c0802c0107d83f0100302000024267000040201c09c00025800010030203a0c8006
  | 6, 0, 10 => 0x400c08240000258000fc300f80802c1f60000423c030200b07d8000940400c080242660000400c390e81f0018000100d00c020041f6000040a4030200b039800010030208e0000960008d0100302000025800010030208c0000960000400c080040022d800010030200b2280060000400c37004430018000108900c0802c0060000400c08220000258000101e02027000096
  | 6, 0, 11 => 0x6e2600802c010298000109700c0802c1f6000030201b000091618000346e0200b0285860000400c080000925980001095020012500960002500c080041b0258000109300c08000096000040340802c012498000100d00c1d0801f60003f0343e0200b0e180001003020370002660000400c1d004000258000100302032000916010030200b1107e001c000101500c0802c326
  | 6, 0, 12 => 0x40340302c0128d8000100302001000a2600004034030743a07d8000100d0500802c3260000d0500802c1316180001003020a10040060000400c08000092818000100827c010000960000400c0b10c320018000100d00c9e2741f60002a0100310c0002580000c080dc0106c0060009c00c080049b025800010030209a0000960000400c390e85307d800010032640802c1f6
  | 6, 0, 13 => 0x400c08004002b180001003020ab0040060000d00c0802c012a980001003020002a4096000040c00802c2707d8002a00400c08000096000040c0030202007d800010030200b29c1f6000a6034030200b04d8000103000c081d41f6000031b8080040002580001003020a50040060001601003020000258000100811027000096000031140b0040013180001003020a4000096
  | 6, 0, 14 => 0x250100302009161800010b00200b0041f6000040340802c270e1800010030200b0e00760000403403020200e18002bc0400c0802c0060000d1b80802c340298000100302032000096000042b803020000258000102d00c0802c1060000d00c390e81b07d8000100d00c081d43860000400cad020000258000343e0200b1f85860000400c0811c000258000100307043000096
  | 6, 0, 15 => 0x4034030e4b607d8000101102001000096000040780310c000258001f4040c0030200b6000040c0030203a07d8002d41200c0802c1f60000400c080dc00161800010032d0012cc0960000d2c8030200b04d8000940400c08004096000030200b06c320018000940400c080dc0160000400c082c40002580400c0802c7e0002670002a00c0806c000258000102d0440802c1f6
  | 6, 1, 0 => 0x400c0802c1f01d800010032fc0100009600004034030e42007d8000100d2f80802c3260000400c0802cbd001800010032f0080000960000d2ec030200b1f18000100d00c080e83860000400c390040002580001003020001f00960000400c082e800025800010030200b2e4326000042e0030200b07d8000100110c27000096000042dc030200b005800054031200b004136
  | 7, 0, 0 => 0x400c0802c0114c1070002a010c900c0802c007000040341e00c083201f70000d0209f02c0106c1f7000040340831c0109c1f7000c60a80400c0802c1f70002a00c0802c5306c1f7000040780302001000097000c53100d00c080041f70000400cc30200114c1f700004034081102707c09700004308030200b0041f70000403403304011d44c7000c0054030200b0041370000400c08004001300970002a0100d00c08000097
  | 7, 0, 1 => 0x400c1a02c0107c00700004034030200133c1f70001900c1802c0107c0070007d0100d00c0802c4670000400c0802c1f0001770007d0100d338030200b7000040341e00c080801f700004034030200b07ccd7000040345d00c081d41f700004034030044307ccc70007d034030204502c01700004034030200b0c80070002a0100d00c0832c1f70000d00c6e0200107c0970000400c0802c1f160ca70007d010030200b110537
  | 7, 0, 2 => 0x40ec0d00c0807c587000043480802c0114c0a70000d00c081107506c1f7000620100d00c081d41f7000043440d00c0802c1f70007d0100d00c4802c01700004034031200b1541f70000400c4d02c0110c1f7000a80100d00c0807c0970000400c9802c0110c1f7000d00100d00c0802c0170007d0100d0200b09c477000040345f178011d41f700004078030740b07c0070000403408004c809c1f7000030200b0701b07c007
  | 7, 0, 3 => 0x4034030200b3641f70000d00c0802ca406c1f7000c61f40400c080040970000400c081340b2301f70000400c081d41f0002670000400c011d44314c1f7000c6010030200b3601f7000d70100d00c080041f7000040440802c0114c1f70000400c080045307ccc70000d00c0802cd606c1f7000040780302c4314c1f7000d50102d00c0802c1f7000d41f4040340300443700004034030200134c1f700004324030200b100007
  | 7, 0, 4 => 0x620100d0200b09c1f700004034032b40807c097000040340302c4307c7c70000400c0802c0107cca700004034030704307c0970000403403020dd0041f7000030201802c0104c0070000400c2302c0107c007000030200b06c2207c0070000400c0802cdc14c1f700004034030208e36c1f700004034030200107cac700004034da00c0807c587000040340302c432e81f70002a0100d00c0b2181f7000d5048030200b2901f7
  | 7, 0, 5 => 0xd41f40400c080045370000d078bb00c0802c1f700004034030200b3787c70100d00c0802c011f80080007d01051034030200b70007d0100d00c5002c017000af0100d00c0802c1f7000040200b09c1f0002670000402c0110c2714c1f70007d0100302c0110c00700004034030201f0c809700004034ae00c0807c09700004078030201f00009700004034031bc0b0701f70000400c081185307c0970000d0200b1102706c1f7
  | 7, 0, 6 => 0x400c0802ce53901f70000438c2900c0802c1f700004034d200c0802c7c70002a010030200b04c0070000400c0802c5307c7c7000040200109c1f00009700004034030200b004e270000400c080705307c09700004384033800b1101f7000c0034031200b004137000d42347d0100d00c0870000400c0802c532e81f7000040ec0d00c080041f72a004034030205e02c1f800004034df0200b0041f70007d0100d00c0802c227
  | 7, 0, 7 => 0x4034030200b2381f70000400cbc0200b14c1f7000c0034030200b0701370008d0100d00c0802c1f70003f0343e0200b1101f70007d3a00400c0802c0170002a0100d00ce70201f7000d50100302001000097000250a80400c0802c1f7000040a4030200b07c007000690100d00c081d41f70000400c08118e614c1f700004034700200b0701f7000a8034030200b06c1f70000400c0802c0114c1f70000400c3902c0114c1f7
  | 7, 0, 8 => 0x40340302c013b41f70000400cbf02c0114c1f7000040202e02c0107c0070000400c0802cec14c1f7000c61f4030200b0041b7000000100d00c390e81f60007d0100d00c081d45870002a034030201b07c0970002a0100d00ceb02c1f70007d0100d0500802c0170008d1f40400c0802c00700004034140200b1541f7000690100d00c080801f70000400c083a80107c0070000403403020751a81f700004034033a40802c1f7
  | 7, 0, 9 => 0x43c4030200b0040070000400c0802c3407c00700004034f00200b0041f7000ef034030200b0041f70000403403020013b80970007d0100d00c0831c017000030200b1185306c1f70007d0100d00c081100970000d00cad0200b06c1f70000403403020010400970000d00c0802c4706c1f70000d00c0b0704306c1f700004054030200b1101f7000690100d0200b09c1f70000400c0802c3107c0070000400c0802c7807c007
  | 7, 0, 10 => 0x7d0100d00c08004c870000d00c0b10c1b0881f70000400c083d40107c00700004034030201c0000970000d00c0802ce406c1f700004034030200b004f47000d40a804034030201f700004034f300c0802c1f70000400c0802c013c81f70100d00c3e0200b0040e80007d0100d0200b09c5870000d00c0802c1b07c3270000d2b8030200b06c1f700003020011d41b07c0070001e00c0802c1b07c007000040340802c271a81f7
  | 7, 0, 11 => 0x43ec0d00c080041f7000000a80400c0800009600004034fa00c0802c1f700004324030200b0700070007d0100d078030200b70002a0100d00cf902c1f7000040341e00c080e81f7000f83000d00c0802c0170000802c0109c1b07c00700004078030740b14c1f7000c6010030200b0701f70000d00cf71140b0041f700004034d20200102809700004034033040b004f67000030200b0705306c1f70001900c1802c0114c1f7
  | 7, 0, 12 => 0x100034030200b0041f70000d00cc30200106c1f70000400c0802ce507c5870000400c0802c3c07c007000043fc0d00c080041f700004034031bc011d41f70002a010030200b07c0070007d0100d174030200b70002a010030e40b07c0070002a0100d00cfe02c1f700004034030740b07c7c700004034030200b3f41f7000c0034140200b00413700004034110200107c097000040341e00c4307c09700004034033f00802c1f7
  | 7, 0, 13 => 0x40340110c2707c097000d5048030200b0041070000d00c0802c0106c107000030200b14c1b0881f70000400c08004b93201f7001020100d00c0802c01700000010030200b0c80060007d0100d0200b0042770000400c081340107c097000c003403020c700413700004034080e80109c1f700004034034040802c1f7000040340802c5509c1f70000400c980200107c097000040340302c0110c0e70007d0100d17c5e02c017
  | 7, 0, 14 => 0x40342d00c081d41f70000403403020ba07c0970000403403020014181f70007d010030200b0002670007d0100302c0110c53700004078030205307c0970003f0f80802c0107c0070000400cb43800b0041f70000400d0502c014101f7000040342900c0b10c1f700004034030200b07d0370000d00c081140b1101f70000400c08004b91d41f70007d034030200b1101b70007d18804034030200b700004078030200b2e41f7
  | 7, 0, 15 => 0x10b0100d00d0a02c017000040340302c7810c1f700004034031200b1101f7000040200b004b909c1f7000c003403020011d4137001090100d00c0802c1f70000400c0802c0114c0e7000c00341e00c0802c1370002a0100d00c084201f70000400c0802c4007c00700004034030e40107c0970008d1f4040340302c43700004034030201f1f009700004034033a80110c1f70000403470020011d41f7001070100d00c0802c1f7
  | 7, 1, 0 => 0xd0440802c0106c1f7000040a4030200b14c1f70000d00c080041b07ccc70000d0780302c4306c1f7000040340802d0e09c1f7000040340302c3410c1f7000040342d0200b09c1f700004034030200b07cbd7000040200109c5307c0970000d3480802c0106c0a700004034032f00807c0970007d0100302001000097000040340302c3110c1f700004034030200b4341f70000400d0c0200b0041f7000620100d00c6102c1f7
  | 7, 1, 1 => 0x400c0802c011f8007000030204d02c0106c1f7000032600802c0106c1f700004034033d40110c1f700004444030200b0041f70008d1f40400c0802c53700004034030210f0041f70000400c083a80114c1f70000400d100200b004007000c00340802c0109c1370002a0100d0207509c1f700004034032fc0107c097000d5048030200b07c58700004034030210f2e81f7000d5048110200b0041f70000d00c011d44306c1f7
  | 7, 1, 2 => 0x40340339c080701f7000a80100d00c9e02c1f700004034030200b07d13700025010030200b0701f7000040340827c0b07c587000040341e00c0800009700004034031400b1101f70000d02c0110c2706c1f700004384033800b2201f700004034030200b4481f70000400c0802c3114c1f70000400c0b1104307c0070000400c0802c1c04c0070000400c0802c7814c1f70007d1a404034030200b7000690100d00c080e81f7
  | 7, 1, 3 => 0x19034030600107c0970000432403020011d40070000d00c0802c1b2e81f7000040347b0200b07c0a70002a0100d00c0b10c1f7000043241e00c0802c007000c601003020011d41f700003020011d45306c1f7000c60101e00c0802c1f70001e00c0802c5306c1f700004034030200b2901070000400c0802c3414c1f70000403403021142101f70002a010030200b07cca7000d41f40d00c080041b70007d0100d00c0802c6a7
  | 7, 1, 4 => 0x7d00c0802c0106c0070007d0111903403020017000040340800427000097000d5048030200b0041f70000400c083d40114c1f7000040340802c014600a70000d00c0802c0106c1f7000040341e00c0832c1f70000d00c3902c0106c1f70000400c0802ce545c1f70000d00c0802c1b07c7c7000040341e00c1d07c097000040204d27c0b0041f70000d00c080701b07c0970000403403020014581f70000d0211502c0106c1f7
  | 7, 1, 5 => 0xd00c0806c2207c09700004034030211c02c1f7000040340832c0109c1f70002a010030200b14c1f70000d00cbf02c0106c1f70000400c0802c4607c0070002a010030e40b14c1f700004034140200b1101f7000043240802c0109c0070002a0103b034030201f7000c60100802c0109c1f70000802c0109c5306c1f7000030204502c0107c00700004034030200b0391b700004468490200107c0970000d00cbc0200b06c1f7
  | 7, 1, 6 => 0x7d0100d00c0110c097000040540302c0110c1f700004034030200b4781f7000040347b00c081d41f70007d0100d00c080e80170000400c4802c0107c00700004034030200b4741f700004034030200b07ca070007d0100d00c0802c557000040340302c4010c1f700004034110200b2901f7000040342900c1d02c1f70002a0100d368030201f7000040200b09c4707c007000f8010030200b004007000d40100d00c080701f7
  | 7, 1, 7 => 0xd078030740b06c1f70000403403021260041f7000040347b0200b09c1f700004034030200b4941f70000d00c6e0200b07c58700004034034900802c1f70007d0100d00d230200170002a034030200b4881f70003f0f80802c0114c1f70000400c0802c534841f700004034033040b1104c70007d0100d00c6f02c0170000d3486e0200b0040a70000403403020014801f70000400c980200b47c1f700000010030201c000096
  | 7, 1, 8 => 0x40342d00c080e81f7000040340302c014ac1f70012a034030200b0041f7000040352900c080040e70011a1240802c0106c1f700004144030200b07c0070007d010030200114c0970000400c5002c0107c007000b50100d00c0802c1f7000040340802c014a01f7000031b8980200b0041f7000040342900c0807c0970007d010030200b004b97000040352700c0802c1f70000400c0802c4014c1f700004034030a0080041f7
  | 7, 1, 9 => 0x4035291ec0802c1f70002501003020011d41f70007d0a80403403020757000250101e00c0802c1f7000040352d0200b0041f7000c0034030200b15413700004034030212c02c1f7000040345f1780b1101f70000400c080047504c0070008d1f404034030200970007d0100d00c0802d0e700004078030200b04c0070007d0100d1c00802c0170000400c0802c2207c007000041480802c0107c0070007d0100d0b4030200b7
  | 7, 1, 10 => 0x2a0100d0203a09c1f70000403403020014bc0970000d00c4502c0110c1f70007d0340302c0110c1b7000040200b0042704c0070000400c0b1104314c1f70000d078030201b07c0970000d00c6e0200b0041f70000d00c080cc0b0041f70000400c080040026c0970002a0100d00c1d02c1f7000c001003020010000970000400c084b80107c00700004034030200b07c247000c61f40400c0802c587000040c0030200b0041f7
  | 7, 1, 11 => 0xd00c081140b2301f70000400c081101f0000970000d00c6e2fc0b0041f7000d50103b00c080041f70013200c0802c014c41f70000d00c1802c0107c367000040340302c4610c1f70000d00c0802c0106c0e700004034080707509c1f70000400c081d41f0005870000400c0802c4607cca7000250100802c0109c1f7000040500802c0107c0070007d0a8040340802c2770000400c080044300009700004034030200b4c01f7
  | 7, 1, 12 => 0x4034030200b004387000030204502c0114c1f70000400c0802c1c07cca7000c61f40400c0802c0170000400c5902c0107c007000041c4030200b0041f70007d00c0802c0114c1b70002a0100d00c3907c097000040200b09c1f0005870000d0a4030200b06c1f7000d40100d078030201f7000044cc0d00c0802c1f70002a0100d00c080dc1f70000400c0831c0107c0070000d0200109c1b07c09700004034030200b07ca97
  | 7, 1, 13 => 0xd00c0802c3106c1f7000040341e00d3702c1f700004384033800107c0970000d00c0802c7806c1f70000400c08004c807c0070000400c0802c4614c1f70007d0100d00c0832c0170002a010030200b3941f700004034030203d0041f7000000101e00c080000960013600c0802c014d41f70008d1f40d00c0802c1b7001340100d0200b09c1f7000d504803020ea0041f70000400cc102c010004c70000d00c083a80106c1f7
  | 7, 1, 14 => 0x4174030200b07c00700004034030200b0405870002a0346500c0802c1f700004034110200b00410700004034931240802c1f70000400c4802c0114c1f7000040353b00c0802c1f70002a0100d00d3a02c1f700004034030200b07c3270000400d390200b0041f700004034030e40b07c327000d40100d0200109c1f700004078030200b07c00700004034030200b4e01f7000040200b09c4714c1f7000040340330c0807c587
  | 7, 1, 15 => 0x40200b0042707c0070000417c5e02c0107c007000040340302c430881f700000010080042700009600004500030200b0041f7000690100d0bc0802c1f700004054030200b4fc1f7000041440d00c0b10c1f70000403403020841d41f7000040ec0d00c080701f70013e1f404034030200b700004034034f40802c1f700004034030200b4f01f70002a0100d00c0843c1f70003f0343e0200107c0970000d00c0802c3406c1f7
  | 7, 2, 0 => 0x400c5002c0114c1f70000400c085140b004007000040340802c2707d4470002a034030e40b06c1f700004034d20200b0285870000400c0802c0150c1f7000040ec51034030201f7000040340802c8409c1f70000d00c0802d4206c1f7000030200b1101b07c00700062010030200b07c0070007d0100d1ec030200b700004034030200b5041f700004054030200107c09700004034da00c080701f70000d00c083d40106c1f7
  | 7, 2, 1 => 0x400c0802d4907c00700004034030200b5201f700004348980200b0040a700004034030200b0041070000400c0802c530881f700004034030200b07c38700004034031d44307c58700004034110200b07c587000040340351c0802c1f700004034030201f160cc7000040340827cf50041f7000042140d00c0802c1f7000d50a81200c0802c1f7000040354600c0802c1f700004144030200b14c1f70002a034030200b06c1f7
  | 7, 2, 2 => 0x40340b10c2707c5870002a0100d0209f02c1f700004034031bc0b1101f70000400c0802c0152c1f70000400c081340b07c5870000400c6402c0107c00700004034030200b0c80a700004528030200b0041f7000040340331c0110c1f70000400c980200b07c5870fc0400c0802c4407c008000040341e0207509c1f700004034030200b04c7c700004034031104307c0970009c034030200b004137000e100ce002c0106c1f7
  | 7, 2, 3 => 0x400c085400b0041f700069010030200b07c0070000d00c0802c4006c1f70007d0100d00c0807075700004034030200b53c1f70000400c081d45307c5870006600c0802c0107c0070000404803020010000970007d0100d00ce7020017000040500802c0114c1f7000045382d00c0802c1f7000040354d00c0802c1f7000251f40400c0802c017000d41f404034030205870007d0114c034030200b70007d0a804034030203a7
  | 7, 2, 4 => 0x400c0802c6c07c00700004034030200b3701f700004034700200b1101f70000400c0802c6a07c00700004034033040b2304c70000400c0831c0114c1f70000d00c081140107c09700004034034dc0b1a81f70003f0103000c0802c1f70007d034030200106c0970000400c081105307c0970001500c0802c0106c1f70000400c080047507cca70000403403004c810c1f7000040340802c8809c1f700004078030200b07cca7
  | 7, 2, 5 => 0x40355300c0802c1f70000400cc102c0114c4c7000045482900c0802c1f70007d0115100c0802c017000040200b0042707cca7000040340809c4707c0970000400c081340b0041f70006d0940400c0802c1f70000400c980200b0041f7000044682900c0802c1f7000c0034030200b11013700004034030204607c0970007d0100d0200b0702770000d00c6e0200b0d01f7000040200b09c5307c5870007d010030200b000587
  | 7, 2, 6 => 0x40340802c8c09c1f700004538030200100009700004034030200b2e81f70000400c982fc0b0041f700004034030e40b2e81f700004034030200b0055670000400c085540107c00700004078030200b14c1f7000d41f404034030200170000d00c0b1104306c1f7000620100d00c0b10c1f700004034030200b07d5470000400c08004c814c1f700004034031200107c09700004034032fc0b07c587000040ec0d078030201f7
  | 7, 2, 7 => 0x400c0802c5507c0070000417c5e02c0114c1f70000400c0802ce50701f70002a034031b80802c1f70003f0100d00c0802c3870000403403020463981f700004034030200b5641f7000040ec0d0200109c1f70000d560030200b0041f70000d00d5702c0106c1f700004034030208e1d41f700004034030200b07c7c70008d0100d00c081d41f70002a0103000c0802c1f700004174030200b14c1f70000400c0b10c1f000267
  | 7, 2, 8 => 0x41440d00c0807c097000c6010030200b1101f70008d0100d0200b09c1f700004034031400107c097000030200b1105306c1f700062010030200b14c1f70000400c0110c1f0000970004f0100d00c0802c1f700019034030600b07c58700004034030200b56c1f7000040200b0042714c1f7000040340302044000097000040340302d5a10c1f70007d010030200b00400700004034030200107c4e70000400c080e80107c007
  | 7, 2, 9 => 0x690100d00c0b10c1f70002a0107100c0802c1f70000457c0802c015781f70006d010030200b07c0070000d0200b09c4706c1f70002501003020010000970000400c08378010000970000d00c0802c4606c1f700004468490200b07c587000040340302c015741f7000040355c00c0802c1f70000400c6f02c0107c00700004324030200b1100070000438c0f00c080041f7000040340802c8e09c1f70007d0100d00c0802c847
  | 7, 2, 10 => 0x40340302c431a81f7000041c00802c0107c0070000d00c0802c015881370000403403020ea0041070000d00c080041b1581f7000040b4030200b07c0070007d0100d07803020757000043480302001000097000040343000c0802c1f70000d0204527c0b0041f70000403403020901d41f700004584030200b0041f70002a0100d00c0802c3870000d00c4802c0106c1f7000c61f42a010030200b70000403403021600041f7
  | 7, 2, 11 => 0x40340302c0159c1f70007d0100d0780802c277000040340302c015981f700004034030200b0385870000400c0802c015941f70007d0116400c0802c01700004034030200b58c1f70000403403074011d41f7000c000c0802c0104c0070002a010030207507c007000d5048030200b0701f70007d0100d00c0b10c58700004034030680b0041f700004034030200b07c17700004034140200107c0970000400c0802d0e07c007
  | 7, 2, 12 => 0x400ce002c015a81f7000c63500400c080041f70000403403304011300970000400c0802c6a14c1f7000d51441200c0802c1f7000040340827c0b0701f70002a0100802c2707c00700051034030200b06c1f70000d00c5002c0106c1f7000040356900c0802c1f7000040340809c1f02458700004034030200b5a01f70000302c0110c1b07c00700069010030200b14c1f70007d0100d00c0802c8870007d0100d020011d4277
  | 7, 2, 13 => 0x45bc0d00c0802c0170007d0100d00c0b0044370002a0100d00cc30201f700004034030e80110c1f7000040340302c5510c1f700004034030200b5b81f70000403403020015b409700004034030200b5b01f70007d010030200b004ca70002a0100d00c085ac1f70000403411020ea0041f70007d010030200b14c587000c61f40400c0802cd87000040349300c081d41f70007d35c0403403020017000040341e00c080dc1f7
  | 7, 2, 14 => 0x403403020015c81f70000d0500802c0106c1f700004034700200b2201f7000040340339c081101f70000400c0802c015c41f700004034030207507c96700025010030200b1101f70000400c0802c7707c00700004034080dc0109c1f700004034930200b09c1f70002a0100d00c0802c10700004078030200b3941f70000403403020015c01f70000400c0802c4404c007000040345d00c0807c09700004034d20200b0d00a7
  | 7, 2, 15 => 0x400c0802c5514c1f70000d00c0831c0106c1f70000400c0b004b910c1f70000400c980200b0d01f7000040342900c0802c1f70000d00c081101b07c097000620100d00c0807c09700004034030200b07d7570000403403020015d01f7001730100d00c0802c1f70007d0103b034030200170000400c0832c0107c0070000d00c081d41b07c587000a80100d00c082741f70007d0100d00c0802c8c7000040345f1780107c097
  | 7, 3, 0 => 0xd00d760200b004137000690100d00c1d02c1f7000040340302d0e10c1f7000040342d00c0b10c1f70007d0100d00c0802c8e70002a0100d3480802c0a70008d1f404034030200b70000d0200b09c1b07c5870000400c0807c000242670000400c0110c5307c09700004034030300802c1f70007d0100d36803020017000040340802c2707c9670007d010030200b0045370000400c080e80114c1f7000040200b3940109c1f7
  | 7, 3, 1 => 0xd078030200b06c1f7000d40100d00c081101f700004034030740b1a81f70000d00c08004c806c1f70000d00c6e0200b0701f7000041ec030200b07c007000c00340302c0110c1370000d00c085e00106c1f70002a0100d00c7510c1f70002a0100d0440802c1f70000400cb4020010000970002a0100d00c0807ccc70000d00cc102c0106c4c70000400c6f02c0114c1f70000400c08134f50041f700004034035dc0b0041f7
  | 7, 3, 2 => 0x1003020440000960002a0100d02c4309c1f7000c60117d00c0802c0170017c0100d00c0802c1f70000d174030200b06c1f70002a010030204d02c1f700004054030200b00413700004384033800b07c5870002a010032600802c1f70000400c085ec0b0041f70017a010030200b14c1f7000d504803020011d41f7000045e40d00c0802c1f70fc04034030204407c098000d50481e00c0802c1f700004034033dc080040e7
  | 7, 3, 3 => 0x4034030200b6001f7000d50480802c0109c1f7000c000c0802c0114c137000690100d00c0807c0970002a010030207514c1f70000d0200b0042706c1f700004034030200b0057f70000d00d3d0204502c1f700004034032fc0b0d01f7000d41f42a0100d00c08700004034030200b5f81f70000d17c5e02c0106c1f70003f0343e0200b07c5870000400c0802d0e14c1f7000041c00802c0114c1f7000040b4030200b14c1f7
  | 7, 3, 4 => 0x40340360c0b0041f7000030200b06c1f0002670000302c0110c5306c1f70007d0100d00c0802458700004054030200b07c58700004608030200b00400700004034030206a07c097000c0034030200b2381370002a0100d00c3902c1f70000403403004430000970000d00c0802c016041f7000c61f40400c0802c1c700004034030200b0042c700062034030200b06c1f70007d0100d00c0802c907000040340827c011d41f7
  | 7, 3, 5 => 0x461c030200b0041f7000000103000c0802c1f6000040340330c086181f7000690346500c0802c1f700004614030200b0041f70000400c080707507c0070001901003020010000970000400ce70200107c0070002a0100802c2714c1f70007d0100d00c1d02c01700004034036100b0041f7000043240302c0110c0070007d0a80400c0802c0070002a010030203a07c0070000400c08004002cc097000c60100302c0110c1f7
  | 7, 3, 6 => 0x7d0100d00c080dc0170000d00c0802c1b6241f70000d00c4802c0107c1370007d0100d24c030200b7000040200b0702707c00700004034030200b1f85870000400c080045300009700004468490200b0c41f7000030200106c1f0000970000400c086200107c007000042000802c0107c0070002a0100d00cbf02c1f7000041fc030200b07c0070000d1b80802c0107c0a7000040340802d1d09c1f7000040340332c0110c1f7
  | 7, 3, 7 => 0x40340330c080701f7000040c01e00c0802c1f7000d4010030200107c00700069034030200b06c1f7001091f404034030200b7000040347b00c0b10c1f70000400c0832c0114c1f700004034081107509c1f70007d0100d00d8b0200b70000400c080041b000097000c62340400c0802c1f70002a0100d00c2102c1f700004054030200b0041f70007d41c04034030200b70fc0400c0802c1f00026800004628030200b0041f7
  | 7, 3, 8 => 0x4034036440b0041f700004034030219002c1f70000463c030200b0041f700004034030200b07010700004638030200b0040070007d0100d00c0802c9670000d00c6e020011d41f700004034031bc0107c0970000d00c0802c6a06c1f7000000100d00c0802c3860000d078031b80802c1f7000040340802ca409c1f70007d010030200b3940170000d00c1802c016341f700004630030200b0041f7000190a80d00c1802c1f7
  | 7, 3, 9 => 0x400c0802c8407c00700003020451340b0041f70000d1b80802c0109c1f700004034030200b65c1f7000041ec030200b14c1f7000a80100d00c081d41f70000400c08658010000970000400c0802d9507cca70000400c08004b907c097000040359400c0802c1f70000400c0802c0164c1f70000400c0802c4407cca70000400c086480b0041f70002a0111a1240802c1f70000d00c081140b07c5870007d034030200b06c587
  | 7, 3, 10 => 0x1990100d00c0802c1f7000250100302c0110c1f70007d0a8040340302c437000040ec0d00c081101f7000c61f40400c080047570002a0100d00c3a10c1f7000c0034030200104c097000040341e00c0802c387000c61f404078030200b700004034d20200b0700a70000400c0b0044304c007000c6010030200b00400700004034030200b6601f700004034700200107c09700004034031200b07c587000040342d00c0807c097
  | 7, 3, 11 => 0x4034030200b66c1f700004034da00c081101f70000d00c081140b0041f70000d0500802c0107c1370007d3541200c0802c0170002a0100d00c0802c0e70000400c081187514c1f70007d034030200b0041b70000d00c080e80106c1f70000d00c0802c5506c1f700004034032b4081d41f700004034030200b07d9a700004034030707510c1f700004034110200b0701f700004034030201c07ccc7000a80100d0200b09c1f7
  | 7, 3, 12 => 0xd00c0802c016701f70000400c0b10c1f0005870000d00c6f02c0106c1f700004034030200b1181f7000040340302000024267000c61f4040200b0042770000400c3e020010000970000400c081340b0701f70002a0100d0202707c09700004034ce00c0802c1f70000400c980200b0701f700004034030207507c3270000400c0802d9514c1f700004034ae00c081d41f700004078030207507c0070000d00c0110c1b07c097
  | 7, 3, 13 => 0x400c080707514c1f7000040780802c2707c007000040341e00c086741f70002a0100d00c083a81f70000400c0802c8e04c0070000400ce70200114c1f70007d0100d0209f02c017000d41f404034030201c70000400c0802c010d8007000040200b1182714c1f700004324030200b0002670007d0a80400c0802c5370002a010030203a14c1f700004034031400b07c587000040340b0704309c1f7000d5048031bc0b0041f7
  | 7, 3, 14 => 0xd0b4030200b06c1f7000040340802ce409c1f7000043240302001000097000c6010030200107c0970000400c086800107c007000030200114c1b07c097000040b4031240802c1f7000d40100d00c0110c1f70000d00c0802c1b07d9f7000043240302037004007000040340802c2707c3270000400c0802c8807c007000030200b004b906c1f700004020011d42707c0070000d00c0802c016781f7000690103000c0802c1f7
  | 7, 3, 15 => 0x40340302c0169c1f70000403403020011d4107000040341e00c0802c1070000400c0802da614c1f700004034030200b6941f700004034140200b07c587000046900d00c0802c1f70000001003004430000960002a034030207506c1f7000030200b005a306c007000040200b0702714c1f700004034036880802c1f70007d010030200b0700070000d00c0802d0e06c1f70000d1c00802c0106c1f7001a1034030200b0041f7
  | 7, 4, 0 => 0x2a0340802c2706c1f70007d0100d00c0802ca47000046ac0d00c0802c1f70000438c03150080041f7000040340302c8410c1f7000046a8030200b004007000d4010030200114c1f70000400cc1020010000970000d00da902c0106c1f700004034030200b07da870002a0100d00c083d41f7000041440d00c0802c1f700004254490200b0041f70007d0100d00c0811075700004034032fc0b0701f70000400c0b0044307c007
  | 7, 4, 1 => 0x6bc04034030200b1101f800004035ae00c0802c1f70000417c03020010000970007d0100d0200b110277000040347b00c0807c097000040347a00c080041f700004034031780b1e01f7000040ec030200107c0070002a0100d00c0802c2c7000040340802c0109c107001ad0100d00c0802c1f700062034030200b07c137000690100d00c0802c3870000400c0802c8c07c007000d423404034030201f7000046b00d00c0802c1f7
  | 7, 4, 2 => 0x40341e00c7510c1f70008d010030200b07c007000040341e00c0807ccc70007d034031b80802c0170000d0f80802c0107c7e700019034030600b0701f700004368030200107c0070000400c0802db114c1f70000d00c080041b00009700004034d2020011d40a7000046c00d00c0802c1f7000e8010030200b0041f70000400c0802c01000f6700004034033040b1305870000400c490200100009700004034031bc0b2901f7
  | 7, 4, 3 => 0x400c0802c130002670007d0100d6dc03020017000a60100d00c0802c1f7000d5010030200b0040e7000041240802c016d81f7001b50100d00c0802c3270000d00c0802c0168db47000c900c0802c0106c0070000400c0802c016cc1f70000403403021b202c1f70000400cc11340b0044c70000400c0802c8414c1f7000c600c0802c0106c1f70000400c0802c8e07c0070002a010e100ce002c1f70000403411020011d41f7
  | 7, 4, 4 => 0x4034011d44309c1f70000400c0802ce51101f700004034030200b6e41f700004034080042707ccc7000040345f1780b07c58700004034030200b6e01f700025010030200b07c2670000400c08134011d41f70007d2a004034030200b700004078030204d02c1f70000400c98020011d41f70000d00c0832c0106c1f700004078032600802c1f70003f0a80d0f80802c1f700004468490200b0701f7000040340802c2753c1f7
  | 7, 4, 5 => 0x400c086f80b004007000040204d02c0109c1f7000040349300dbd02c1f70000403403021bc0041f7000042600802c0109c1f70000403403020752e81f700004035bb00c0802c7c700025010030200107c0970007d0a8040340302009700004078030207514c1f70002a0101500c0802c1f70000400c0800413000097000d41f4040341e00c0870fc040340302001000098001ba0100d00c0802c1f7000040340302c8810c1f7
  | 7, 4, 6 => 0x7d0100d2b8030200b700004034030203a07c3270007d01003020011d400700004034030200b0700e7000d41f404034080042770007d0101e00c0802c0070007d010030200b1185370000400c0b0044307cca70000400c0802c9007c0070000d1ec030200b06c1f700004034030e4011d41f70007d0100d00cad0200b700004034030207507c7c70007d0100d00c0802c4770007d0100d00c0b0704370000400c0b10c5307c587
  | 7, 4, 7 => 0x7d0100d00c0802ce470000403403020017041f70000400c1d02c0107c00700004034f727c0b0041f7000040340802c2707c7c70000403403021c00041f700004034080702707c0970000400c0807c00024587000040340802c272e81f70000403403020390e81f70000400c0802c8814c1f700004020011d42714c1f70007d0100d6fc030200b70007d0100d00c0802c32700004034032f0081d41f7000040780802c2714c1f7
  | 7, 4, 8 => 0xd00c08114f50041f70000400c08380010000970000001003020000242660000400c08004537141f700004035c400c0802c1f70000400c0802c0170c0070007d0100802c0109c007000d5048030200b1101f7000040ec0d00c0110c1f70007d010030200b07053700004034df02c0110c1f7001c2034030200b0041f7000040341e00c0b5741f7000040340302c8c10c1f700025010030200b004ca700004034032fc011d41f7
  | 7, 4, 9 => 0x4034030200b5681f70002500c0802c0106c1f7000040340827c0b1101f70007d0a80d00c0802c1b70002a034030203a06c1f70007d0100d00cc3020017001ca0100d00c0802c1f7000040340302c8e10c1f70000400c080dc0107c0070000424c030200b07c0070008d0100d00c0b10c1f7000030200b0041b04c007001c90100d7200802c01700004034030200b71c1f70000400c0b0044314c1f70000d718030200b06c1f7
  | 7, 4, 10 => 0x4034030208407c0970000d00dcd0200b0041f70000d2ec030200b0041f700004034031400b0c41f7001cc0100d00c3902c1f7000040340372c0802c1f70000d00c6e020cb0041f7000040ec030200114c1f7000040341e00c1d1d41f7000042540802c0107c9470000d00c080707506c1f70001903403060011d41f70000400c0802c8c14c1f70000d00ce70200106c1f7000040345700c0802c1f70002a034030204502c1f7
  | 7, 4, 11 => 0xd0200b0702706c1f70008d010030200b14c1f70000446803020010000970000d00dd00600b0041f700004034030600b1e01f7000030200b06c1f0005870009c01003020010000970002a0100d00c4802c1f700004035cf0200b0041f700004368030200114c1f70000d00c0802dce06c1f700004034031bc0b00410700004034030200b6241f70000400c0802c1f0009670000446849020011d41f7000c50100d00c080040e7
  | 7, 4, 12 => 0xd00dd50200b0041f700004034030200b1b01f70007d0100d0780302c437000d4034030200106c1f700004034030200b1a81f700004034030200b7501f70002a74c0d00c0802c1f700004034b200c0802c1f700004034030200b7481f70000400c0802c01000ca700004034030200b7441f70000d00c081d41b0881f7000690100d00c0802c1f70000400c0800400250097000690100d00c3902c1f70000400c0802c8e14c1f7
  | 7, 4, 13 => 0x2a0100d00c0b69c1f70000d00c0802dda06c1f70009c00c0802c0107c9b70000d0200b09c1b0881f7000040340310c1f02458700004384033800b0701f70000400c08004ee14c09700004034030200b7641f70000400c0802c9a07c0070000400c081780100009700004034030200b7601f70007d0100d00c011d44370000d75c030200b0041f70007d0100d0440802c01700004034030200b7581f70007d0100d00c08004cc7
  | 7, 4, 14 => 0x30f80802c0104c007000040357d00c08004097000030200b0041b07c00700004054031200b0041f7000040341e0202707c0970000400c080040002809700004034030200107c8770003f0343e0200b0701f70007d010030204d02c017000044640d00c080041f700004034031bc0b07c5870007d010032600802c0170002a0100d00c5002c1f70000000c080041b000096000040341e00c0802c0e70002a0100302c4307c007
  | 7, 4, 15 => 0x7d0100d00c0802cba7000040341e00c083a81f700004034030203a2e81f700004054030200b0701f700004035dc00c0802c1f7000040340802c0109c0e7000040348900c0802c1f70007d01003020011d45370007d0101e00c0802c5370000d00c0802c8406c1f7000690100d00c2102c1f7000040342900c081d41f70002a0340376c0802c1f70000400c0802c9014c1f70000d00c6e0200b1101f70007d0100d02c0110c277
  | 7, 5, 0 => 0x4034037800b0041f700004034700200b07c587000040209f02c0107c0070000400c1d02c0114c1f700004034030200b2281f70007d0100d00c3902c01700004034030e43a0041f700004035df0200b0041f70007d0100d00c0802c7c700004034030200b7781f70008d1f4040340302075700004034030dc0110c1f70007d0100d00c08070097000040349300c0b10c1f70000400c0814c1f02458700004034030200b7741f7
  | 7, 5, 1 => 0x4034083a80109c1f70004f1f404034030200b7000c00100d00c0802c327001e2034030200b0041f70007d0100802c0109c5370007d0100d00cbc0200b70002a0100d00c082d81f700004034030200107c8b700004784030200b0041f7000c0034030200b04c5870000400c0802c1f000a070002a0100d0500802c1f700004034290200b09c1f70003f01003020010000970007d0100d00c0802c0170000400c080041f024ca7
  | 7, 5, 2 => 0x400c080dc0114c1f70000424c030200b14c1f7000040340802c3109c1f7000250100d00c08004097000040340802c7809c1f70000d00c0b10c1b07c587000040357702c0109c1f70007d0100d00cbf02c0170002a0100d00c0831c1f700004048030200b004107000040340302c4307c967000c61f40400c0802c4470008d1f4040340802c2770000400c0b3940110c1f70000403403304f50044c70000d078030207506c1f7
  | 7, 5, 3 => 0x438c7200c080041f700004034030200b005e57000040342d00c3902c1f70000d00c0802c8806c1f70000400c08004270000970000d020011d42706c1f70002a0100d00cc102c4c70000d0780802c2706c1f7000047900d00c0802c1f700025010c900c0802c017000040340802c3409c1f70000400c081107507c0070017a0100d00c0802c1f70006d0100d00c0802c1f70000403403021e30041f7000040341e00c083d41f7
  | 7, 5, 4 => 0x7d0640d00c1802c017000030200b14c1b07c5870000403403020017981f70000400c0802c5307c96700004034083d40109c1f7000c0034030200b0041370000400c0802c0168c00700004054140200b0041f70000403403020000245870002a0100d00c391d41f70000400c0802ca407c00700004034030208e07c0970002a0100d00c083201f70008d0100d00c0807c0970002a0100302001000097000040342d00c0802c1f7
  | 7, 5, 5 => 0xd00c0b0044306c1f70000438403380011d41f70000405403020c70041f70002a0100d00c080801f7000030200b0041b07cca70000400c0802c010c800700016010030200b07c00700004324030200b0005870000d00c081140b0701f700004034d2020cb0040a70007d0100d078030740b700004034030200b041e87001e70100d00c0802c1f7000040200b1102707c007000c6010030200b07c5870007d034030200b0701b7
  | 7, 5, 6 => 0x403403020370040070000400c98020cb0041f70000d7ac3e0200b0041f700004034031200b0701f70003f0343e020011d41f7000040340330c081101f7000040340802c017a81f70fc040343e0200b1101f80002a0100d0200b09c1f70007d0111a1240802c017000031b80802c0107c0070000400c08004e614c1f7000040340302c017a44c70002a0100d0e40b09c1f7000d50480302c0110c1f70002a0100d17c5e02c1f7
  | 7, 5, 7 => 0x405403020011d41f7000040541e00c0802c1f700004034030209007c097000d50ec1200c080041f700004034030200b7b81f7000a8010030200b07c0070003b034030200106c1f7000a80341200c0802c1f70002a0100302c4314c1f7000040798a00c0802c1f700004034030200b1101070007d034030200b06c227000c63507d0100302001700004034030200b7b41f70000403403020017b01f70000d00c0802c8c06c1f7
  | 7, 5, 8 => 0x40340827c0b2301f70002a010030201f0000970008d034030200b06c1f70000d00df102c017c01f700004324030200b0040070000d368030200106c1f70009c048030200b0041f7000c6010030200b0041f7000030200b0045306c1f700004034030201f0c89170100d00c0802c4407c7e80007d0100d078030200970000438c0d00c081e01f700004034030200b7bc1f70000400c08060010000970000400c0802c1f000a97
  | 7, 5, 9 => 0x4034110200b1101f7000042b8030200b07c00700004034030204407ccc7000040209f02c0114c1f700025010030200b0041370000400c0802c017c81f70007d0100d0200109c09700004034d20200b1100a700004034031400b0701f7000040540802c0109c1f70000400cad0200b07c0070000400c0802c4707c0070000400c0b0704307c007000040340802c4009c1f700004034030740107c0970000d00c0802c8e06c1f7
  | 7, 5, 10 => 0x400c0802ce407c0070000400c0802c017e400700004034030200b7e01f7000040349300c0807c0970007d0100d00c083a8017001f70100d1780b0041f700004034032fccb0041f70000d0f80802c017d81f7000043840302001000097000047d4030200b1101f70013e0100d00c0802c1f70000403403020017d009700004034030200b7cc1f700004034031107510c1f70000400c0802c1f0c80070007d0100d0a4030200b7
  | 7, 5, 11 => 0x40340339c0807c58700025010030200b07c58700004034031bcea0041f7000040340b1104309c1f70000d00cc11140b0044c700004035fd00c0802c1f70007d0100d00c0802c3170007d0100d00c0802c7870000400c0802c130005870000400c081340b1101f7000d500c0802c017f01f70000400c980200b1101f700004035fb00c0802c1f7000030200b0041b3c81f70000400c0802c017e81f7000040340302ca410c1f7
  | 7, 5, 12 => 0x40340802c017f81f70000d00c6e02c0110c1f70000d00c08114011d41f700004034030201f0249670000449c030200b14c1f7000690fc0d0f80802c1f70000d078030204502c1f70007d03403020011d41b70000400c081107514c1f70007d0341e00c0802c1b70007d0100d00c0802c347000d41f4040340302044700004034030200b4380e700004034140200b0701f70000403403120c70041f70000d00c0802c9006c1f7
  | 7, 5, 13 => 0x4034030200b006037002020102d00c0802c1f70000400c0802c01040007000040340302001040a270007d0100d00c083d40170000403403020461d41f70000400c0802cb107c0070000400e010200b0041f70000438c030200b0041070000400c0802ca414c1f70000d00c1d02c0106c1f70002a00c0802c1b07c0070000400c0802c018001f70000400cc30200107c0070000400c0802c01001ff70000d00c0806c1f024587
  | 7, 5, 14 => 0xd5310030200b0041f700004034033040b0704c7000040347b00e0702c1f70000403403120011d41f70000d0204502c0109c1f70009c00c0802c0104c0070000400c0802c018181f70007d0340802c0109c1b7000a80100d00c0b10c1f7000040200b1102714c1f700004034030200b6541f70007d010030200b1100070000d00c0802e0506c1f7000620100d00c081801f700004034038100802c1f700004034081d42711c1f7
  | 7, 5, 15 => 0x25010030200b0041f7000031b80802c0114c1f7000d40100d00c0807c587000040340802c4609c1f70007d0a804034030200b7000045300d00c0802c1f700004034032fc0b1101f70007d0a804034030e40b7000041280d00c0802c1f70002a0100d00c390e81f700004034030200b07e0a70000400c0802c5307c24700004034038240802c1f70000400c0802c0104c007000000940400c080040960000d00c0802c1b8201f7
  | 7, 6, 0 => 0x10030200002458600004034030200b0060b7000d5048030200107c097000043480802c010000a70007d010e100ce002c0170000403403021880041f700004034033ac0b0041f70002a0100d00c6f02c1f700004034800200b0041f70000400cb402c0107cb37000c61f40400c0b00443700004034033ac0b2e81f70002a0100d00c4307c0970000d00c080dc0106c1f70000d24c030200b06c1f70002a0100d1ac0802c1f7
  | 7, 6, 1 => 0x2a010030200b2e41f7000041440d00c081d41f70000403403140011d41f70000d00c0802c018381f70007d0fc0d0f80802c017000030200b3940106c1f7000040340302c4307c3270000400c011d44307c007000040440802c0107c007000040345f1780b0701f70000400c080041f000cc7000040780302c4307c0070020d0100d00c0802c017000a8010030200b14c1f70000400e0c020010000970000400c0b1184314c1f7
  | 7, 6, 2 => 0x2a0100d1c00802c1f700004054030200b1541f7000040340827c0107c097000040482900c0802c1f70007d0100d00c0802c4070002a010030205307c097000040340302ce410c1f70000400c081340b84c1f70000403414020c70041f7002120100d00c0802c1f784404034030200b1101f800004254030200100009700019034030600b1101f7002100100d00c0802c1f70000d00c0883c0b0041370000d00c0802c1b07c967
  | 7, 6, 3 => 0x41440d0200b09c1f70000403403020a10041f700004468490200b1101f70000d85c0802c018581f70007d0100d00c0802cd870000d3cc031b80802c1f70000400cad0200b14c1f7000c62347d010030200b70000402c0110c2707c00700004034038540802c1f7000d40100d00c080041f700004034030221402c1f70000400c0802c4714c1f70000400c0b0704314c1f70007d0101500c0802c01700004034030200b378327
  | 7, 6, 4 => 0x400c3902c0107c00700004034034dc0b0041f70002a0100d2f80802c1f70000403414020011d41f70000400c0802c1f0007c700004034030200b8601f70000400c080701f0000970002a010030200b0c80070000400c0802cba07c0070000400c0802c5307c327000042b8030200b14c1f7000040340802c270881f70002a0100d00c087981f7000d41f40400c080040070002a3000d00c0802c137000000100302037004006
  | 7, 6, 5 => 0x40340802c0187c1f700004034030200b0061e7000040341e00c0831c1f70000400c0802c013b8ca70007d0100d00c0b1104370000400cbc0200b07c007000040340302c0110c1070021d6380d00c0802c01700004034030200b8701f70000d00c0886c0106c1f700004034030200b6c41f70001200c0802c018681f70000400c0802ce414c1f70000400c0802c0107c0070002a0340302c4306c1f700004034030200b8641f7
  | 7, 6, 6 => 0xd00c4502c0107c4c70000400cbf02c0107c00700004034030200b1100e7000045382900c0802c1f700004034081d42707c587
  | 8, 0, 0 => 0x3f034030200b0041b07e0000100d00c0802c0107c32800004034ae00c0802c0107e000000040341e00c081d41f700004034030200b0062107e000010c9034030200b07c58800004078030200b0041f00200031404034030200b0701f800004034030222002c0107e000010030200b1180114c1f80000400c0802c0107c001320000a804034030200b07c00800004034032b40802c0107e0000100d00c0802c0168c1f80002a010e3034030200b07e0000100d048030200b0701f8
  | 8, 0, 1 => 0x1f404034030200b071c000000400c0802c5307c587000040345f00c0802c1f162000034030200b0042706c1f8000040340339c0802c0107e00001003304081340b0041f800004034030200b0062207e0000100d00c080600107c09800004034031b80802c0107e00000004034080047509c1f700004034033040802c1f162000000040341e0200b09c1f700004034038300b0044307e000000040340302c4307c587000041440d048030200b07e00035404034030200b1101f8
  | 8, 0, 2 => 0xd4a4030200b0041b07e00089404034030200b0041f8000043840d00c080041f0260000100d00cc10200b0041f800004034033dc0802c4407e0000100d078030222402c1f8000040362300c0802c0107e000000040340302c0110c1f7000c61f40400c0802c0107e0000000400c0802c0107cca70000400c0802c0114d3507e0000100d00c490200b07c5880002a034030200b0041b07e0000100d00c0802ce50041f80000400e0c0200b0045307e000010c9034030200b0041f8
  | 8, 0, 3 => 0x100d00c0802c8e07dc0030004034030200b1541f80000023404034030200b07dc000100d0780302c0110c1f8000d5010e300c0802c0107e0000100d04803020011d41f8000000100d368030200107dc000100d348030200b0701f80000403412078030200b07e0000100d00c0802c1f04c58800000010030200b0045307dc0001226034030200b0041f800004034088900b0042707e00035004034030200b0041f800004034030200b005f907e000000040ec0d00c080041f7
  | 8, 0, 4 => 0x4078030200b0045307e0001f404034030200b1101f80000400c0802c0114c1f1320000100d00c0802c0107c1080002a0100d00c0802c5307e0000100d0480802c0109c1f80007d0100d00c0802c0110e0000100d00c0802c0107dff800004034030200b0058d07e000314040341e00c0802c1f8000190a804034030200b07e000034030201802c0106c1f8000d5010030200b0041f0020001f4c00100d00c0802c018000d50341200c0802c0107e0000100d00c0802c0189c1f8
  | 8, 0, 5 => 0x190100d00c5e02c0107e0000100d00c0802c1c07c008000000100d00c0802c9007dc000114e03403020011d41f8000045380d078030200b07e000010e3034030200b0701f80000403403020e002c1f1620000100d00c0802c0107c7c80002a0100d00c0802c1b07e0003840d00c0802c0106c1f800004034030200b0041f04e000010034140802c0114c1f800004034030200b004ba07e0000100d00c0802c013b81f8000c50100d0200b0042707e0000100d00c088a00b3901f8
  | 8, 0, 6 => 0x1af0100d00c0802c0107e00042c04034030200b0041f8000001f4040340802c0109dc000100d00c088ac0b0041f800004034030200b8a80107e0000114e0340802c0109c1f800004034030200b0062907e00000004034030740b0041f7000000a80400c0802c1f001c000100d00e0c0200107c0980000400cf70200b0041f00200000004034030201f02458700004034d20200b0041f02a0000007d0100d00c0800475700004034032f00802c0107e0000007d0100d078030200b7
  | 8, 0, 7 => 0x2a0100d00c080e40b07e0000122c034030200b0041f8000040340802cde0042707e0001f4046380d00c0802c018000c5010e3034030200107e0000a804034030200b07c328000040341e00c1d02c0107e0000100d34803020011d41f8000040341e348030200b07e000354040340302c0110c1f8000d41f404034030200107e000000040349300c0802c1f7000044680d00c0802c1f1620000100d00c08378011d41f8000040341e00c0802cde07e0000100d00c08378013201f8
  | 8, 0, 8 => 0xd5010030200b0045307e0000100d00c0802c1f028588000040ec0d00c0802c0107e0000115f00c0802c0114c1f80000d00e0c0200b0041b07e0000000d00c0802c1b07c58700004034d20200b0042707e0000100d00c088b40b0041f800004034031500802c0107e0001f40400c0802c0107c008000000100d00c0802c1f259c000a804034030f80802c1f800000010030200b3940107dc001f404034030222402c01800004034030222802c1f1620000100d00c081780b07c588
  | 8, 0, 9 => 0x21d0100d00c0802c0107e0000100d00cc1020f50041f800004034030200b1185307e000010e30341e00c0802c1f80002a010c9034030200b07e0000100d078030200107c0980007d0100d048030200b0060000100d368030200b0041f8000045480d00c0802c0107e0000100d00c080041f130098000c61f404034030200b0060000100d00c0802c018c01f8000048bc0d00c0802c0107e0000111a034030200b0041f800004034030222e02c0107e00027004034030200b0041f8
  | 8, 0, 10 => 0x2250a804034030200b07e00030004034030200b1101f8000040340802c0109c1f0020000100d00c0802c1c14c1f8000040342900c0802c0107e000010e30340802c0109c1f80002a0100d00cc10200b07e000000d5048030200b0041f700000034030200b0041b07dc000fc04034030200b07c588000000a8040340302c4307dc0006404034030200b0701f80007d31404034030200b0060000100d00c080047507c00800004034033dc0b0044307e0000100d078030200b07c008
  | 8, 0, 11 => 0xd00c0802c0106c1f132000034030201802c0107c1380007d0100d00c084280b0060000100d00c0802c2707c5880002a0100d00c490200b07e0001f4045380d00c0802c01800004034030200b0701b07e000000040340827c0b0041f7000190100d00c1802c0107e0000002a010030200b14c1f70002a0100d17c030200b07e0000100d00c0802c4410c1f80000400cf70200b0045307e0002347d0100d00c0802c018000043240d00c0802c4007e0001f4040357d00c0802c018
  | 8, 0, 12 => 0x2a0100d00c0802cba07e0001f404034030200b378018000000100d00c081107507dc0001233034030200b0041f8000040352900c0802c1f1620000100d8c8030200b0041f800004034030200b0041f03a0000100d00c0802c1b0881f80000d00c0802c0106d3107e0000000400c0802c1c07c0070000403631078030200b07e0001f4040340302c0110c1f800004034030200b0056a07e0000341e00c0802c0106c1f800004034030200b005e907e0000fc04034030200b0041f8
  | 8, 0, 13 => 0x4034032600802c0107e0000100d00c0802c015881f80000400c0802cde004b907e000064040341e00c0802c1f8000040341e194030200b07e0007dc04034030200b0041f80008d1f404034030200b07e0000100d00c080600b07c588000000100d0200b1102707dc000100d7d4030200b0041f80007d0100d348030200b0060000100d00c0802c0107e3480007d010030200b0045307e00035404034030200107c0980002a0100d00c3902c0107e0000a804034030200b07c138
  | 8, 0, 14 => 0x2a004034030200b07dc000100d00dd00200b0041f80002a0100d00c083800b07e0000111a034030200b0c41f80000403403020011d45307e000010030200b0044307c00800004034030200b0041f4be0000100d078030200b14c1f800004034f100c0802c0107e000010030200b0041f0009b8000c0010030200b0041f0020000100d00c3e0200b0701f8002350100d00c0802c0107e0000000d00c6e0200b0041f700004034030204d02c0107e0000640403403020011d41f8
  | 8, 0, 15 => 0x100d00c0b0704307dc003540d00c0802c0106c1f8000003187d010030200b005c000100d0200b0042714c1f8001c90100d00c0802c0107e0000002a0100d00c0807c0970007d0100d00c0802c01002000010c9034030200b0701f80000403403020011d41b07e0000100d078030200b06c1f800004034030200b0061a07e0001f40438c0d00c0802c01800004034038d80802c0107e000010e1034030200b07c5880000d00cc10204502c0107e000064040340802c0109c1f8
  | 8, 1, 0 => 0x4034030200b0063807e000010e1034030200b0041f8000c50100d00c0802c4407e0000a8044680d00c0802c1f80000400c0802c0114d0407e0000100d00e370200b0041f800004034033040802c1c07e00000004034030200b07c327000040352900cf70200107e00000004034ae00c0802c1f70000001003020011d41f001c000100d0200b0042706c1f8000000101e00c0802c1f001c000100d048030200b1101f800000010030200b1185307dc0000004034032b40802c1f7
  | 8, 1, 1 => 0xc00100d00c0b0044307e000034033dc0802c0106c1f800004034d200c0832c0107e0000fc040343e0200b0041f80007d0100d00c080041f026000010030223b02c0114c1f800004034035d80802c0107e0000a804034030222802c1f80002a0100d00c081780b07e0008e804034030200b0041f800004034031240802c1c07e000000040200b0042707c00700000010030200b0705307dc000100d17c030200b0701f8002390100d00c0802c0107e000010e3034030200b4381f8
  | 8, 1, 2 => 0x3f0a804034030200b07e0003000400c0802c0114c1f800004034030200b0701f04e0000100d1c8030200b0041f800004034030200b0041f1fa000010030222402c0107c008000d50100d00c0802ca407e0000100d00d100200b0041f8000001f404034030200b111c000100d00c3e020011d41f8000000100d00c0802c01041c000a804034030200b07c0a800004034030200b1180107e0000111a034490200b0041f8000000a80d00c0802c1b07dc00000040340330c080041f7
  | 8, 1, 3 => 0x4034d200c0802c4407e0001f40d00c0802c0106c1f800004034030200b0063c07e0000100d00c0802c014d41f8000040340802c0109e2207e00001051034030200b0041f8000000100d00c011d44307dc0000004034110200b0041f7000000100d00c080041f331c00000040341e00c0b10c1f70007d06404034030200b0060000101200c0802c0107c0080000400c0802c0110c5307e00000004034d20200b0040a7000043240d00c080047507e000010c90341e00c0802c1f8
  | 8, 1, 4 => 0x23f0100d00c0802c0107e0003e004034030200b0041f8000000100d02c0110c2707dc000a804034030200b09c1f80000403403020e002c1c07e0000100d00e3e0200b0041f800000010030204d02c0107dc000100d254030200b0041f8002020100d00c0802c0107e0000000400c980200b0041f70000403403304080047507e0001f404034030200b004538000040341e00cc10200b07e000010c90340802c0109c1f800004034030200b0063d07e0003140400c0802c0107c008
  | 8, 1, 5 => 0x1f40400c0802c01001c0001240034030200b0041f800004538030200b0041f00200000004034030e40b0041f7000000100d00c0802c1f1f1c0000004034030201c07c09700004034c10200b0042707e00000004034030200b2e81f70000403403124080047507e0000100d00c0802c1f1305880000001003020011d45307dc000100d17c03020011d41f800004034030204502c0107e00000004078030200b14c1f70007d0100d00c0802c0106e000000d41f40403403020017
  | 8, 1, 6 => 0x400c0802c0114d5e07e0000100d00c080047507c138000040340302c0110c1f90a0000100d078030200b07c1380000474c0d00c0802c0107e0000100d00c0802c019041f8000044680d00c0802c1c07e00000004034032fc0b0041f700004034030200b1101f0020000100d00c0802c016d81f800004034038900b0044307e000034030200b0041b07db480002a0100d4a4030200b07e000010e3034030200b1101f8000000100802c0109c5307dc0000004034032f00802c1f7
  | 8, 1, 7 => 0x4034030200b0053107e0000100d00cc30200b0041f8000c00100d00c080041f026000010030222402c0114c1f800004034030222802c1c07e0000100d174030200b0041f8000043840d00ce002c0107e0000100d00c081780b0701f8000044680d00c5002c0107e0000100d00d050200b0041f8000040341200c0b0044307e0000940400c0802c0107c0080000490c0d00c0802c0107e000010030200b3780107c0080002a0100d00c080600b07e0000100d078030200b07c7c8
  | 8, 1, 8 => 0x111a1240802c0107dc000a8043840d00c0802c1f8000040ec0d048030200107e0000100d00c0802c1c07c0a8000040340376c0802c0107e0001f404034030f80802c01800004034030200110c1f026000000040341e00c1d02c1f700000034030200b0701b07dc00314040340302c0110c1f8002110100d00c0802c0107e00000019034030600b0041f7000040340802c0109c1f04e000010d200c0802c0107c00800004034030200b0064407e00035404034030200b004108
  | 8, 1, 9 => 0x438c030200b0041f0020000007d0100d00c0b00443700004035bb00c0802c0107e000000040341e00c0807c097000045380d00c0b0044307e0000100d00cc102c0107c4c8000d50100d00c0802c1f1620000fc04034030200b0701f8000d50100d0440802c0107e0001f4043240d00c0802c018000040340302c0110e4507e0003140400c0802c0114c1f800000034030200b06c2207dc000100d00c08380011d41f8000040341500c0802c0107e0000101200c0802c0114c1f8
  | 8, 1, 10 => 0x100d0a4030200b07dc000100d00c0802c1c09c1f8000044680d00c080047507e0000111a0341e00c0802c1f800004538030200b0045307e0001a404034030200b0041f8000190100d00c0802c4407e000034030200b0044306c1f8000000100d0200109c1f025c000100d00c0802e460041f800004034030200b005fc07e0001f404034033040802c018000000100d00c0802c01039c003000d00c0802c0106c1f8001cc0100d00c0802c0107e0000100d00c0802c0107d6d8
  | 8, 1, 11 => 0x4034033dc0802c1f1620000100d3480302c0110c1f800004034030200b1105307e0000008d1f404034030200b7000040364800c0802c0107e00035404034030200b0041f80007d0100d00c490200b0060000100d00c0802c011a81f80003f0100d0205e02c0107e0000100d00e470200b0041f8000040355f00c0802c0107e0000007d010030200b0045370007d0100d17c030200b0060000100d00c0b3780110c1f8000045480d078030200b07e0003507d0100d00c0802c018
  | 8, 1, 12 => 0x40341e0a4030200b07e000010030200b3780114c1f80000003403020011d41b07dc00010c4034030200b0041f8000040352900c0802c1c07e0000000d078030200b06c1f700004034030200b1101b07e000010032d00802c0107c0080000d85c030200b0041b07e00438c0d00c3e0200b0041f90002a0100d00e0c0200b07e0000100d00c08178011d41f8000040341e00c088a00b07e0000100d00e490200b0041f8000044680d0200b0042707e0000100d00c085140b0041f8
  | 8, 1, 13 => 0x4035eb00c0802c0107e0000124a034030200b0041f8000000a804034030200b07dc000fc0403403020011d41f80000438c0d00c0b0044307e0000fc040341e00c0802c1f8000000a804034030e40b07dc000100d048030200107c09800004034030201802c1c07e0000000d0200b0042706c1f700000010030200b1101f001c00010d200c0802c0114c1f80007d0100d00c0802c0104e0000100d0222802c0109c1f80000403403020011d41f02a0008082a0100d00c0802c1f8
  | 8, 1, 14 => 0x438c030200b0045307e0001f40403403020e002c018000000fc0d0f80802c0107dc00034030222402c0106c1f8000043840d00c0802c1c07e0000fc040340802c0109c1f80010b1f404034030200b0060000100d8c81e00c0802c1f800019010030200b0041f0020000124b034030200b0041f800000010e100ce002c0107dc00010030200b0041f000b380007d0100d00dc80200b0060001f404034030200b07c588001b50100d00c0802c0107e0000100d00c0b0044307c008
  | 8, 1, 15 => 0x4034030200b005f607e000010030200b0041b07c0080000d048030200b0041b07e0000100d00c0802c019381f8000001f4040340302001025c0000004054030200b0041f7000045380d00c080041f0260000a80403403020011d41f800004034039340802c0107e0000a8040341e00c0802c1f800004034030f80802c4407e0000100d00c080047509c1f80000400c0802c0114c1f0020000124c034030200b0041f80002a0100d00c0802c1f1320000100d0b4030200b0041f8
  | 8, 2, 0 => 0x690fc04034030200b07e0000100d00c083780107c098000d50100d00c083a80107e000000040340302c4410c1f70007d0111a034030200b0060000100d00c089480b0041f80000403529078030200b07e000010c9034030200b1101f8000c5034030200b0041b07e0000100d00c0802c0107e518000040340802c0109c1f8d20000a8040340802c0109c1f8000049400d00c0802c0107e00093c04034030200b0041f800004034033dcc102c0107e0001f404034030200b0041f8
  | 8, 2, 1 => 0x10030200b1105307dc000100d17c030200b1101f8001cc0a804034030200b07e0000100d00c0802c0107db48000c0034030200b0041f04e0005380d00c0802c0106c1f80007d0100d00c088a00b0060001f404034030205e02c0180002a0100d00c2f0200b07e0008747d0100d00c0802c01800004034d200c080041f02600094c04034030200b0041f80000403403020180047507e0000100d4a40802c0109c1f800004034033040802c4407e000010030200b6580107c008
  | 8, 2, 2 => 0x4034030200b07c0009a0000100d00c0b0044314c1f80000400c3e0200b0041f002000010e103403020011d41f8000000100d0200b09c4707dc00010e10341e00c0802c1f8000690a804034030200b07e000010030200b0045307cca8000000100d00c0802c4607dc001f404034030200b0040a8002550100d00c0802c0107e0000000d00c081140b0041f700004034031240802c4407e000064040340302c0110c1f8000001f40d00c0802c0106dc000100d950030200b0041f8
  | 8, 2, 3 => 0xc00100d00c0802c1f162000010c900c0802c0107c0080000d348030200b0041b07e0000100d00c0802c4407c138000043840d0200b0042707e0000100d00c080041f000098000040340302c0110c1b07e0001f43f0100d00c0802c01800004034033dc0802c7807e0000640400c0802c0114c1f80000d00c0802cde0041b07e0003542a0100d00c0802c1f8000000100d00c4802c0107dc000100d00c089580b0041f80000d00c0802c0106df007e00030004034030200b004138
  | 8, 2, 4 => 0x2a0100d00cf70200b07e000034037c40802c0106c1f80007d0a804034030200b0060000a804034030203a0041f80000400cc10200b0041f0020000100d00c0802c1c07c4c80007d0100d00c0802c0109e0000100d00c0802e580041f80000400c0802c0114c1b07e000000041440d00c0802c1f7000000100d00c5002c0107dc000100d00c0802c4307c588000000100302c0110c1f001c000100d00c088ec0b0041f80000438c0d4a4030200107e00001257034030200b0041f8
  | 8, 2, 5 => 0x100d00c081101f025c001f4040352900c0802c0180000403403830080047507e00000004034030207507c587000040341e00e0c0200b07e0000100d00c0802c014601f80000d00c0802c0106c1f00200000004034140200b0041f7000e3034030200b0041b07e000010031240802c0107c00800004034030200b0041f26e00030004034030200b0041f80000403403020e002c4407e0006d42a0100d00c0802c1f80000417c030200b0041f0020004d80400c0802c0114c1f8
  | 8, 2, 6 => 0xd348031b80802c0107e00001259034030200b0041f8000043240d00c0b0044307e0001f42a0100d00c0802c1f8000044680d00c0802c4407e0000100d85c030200b0041f80000400c0802c0107c130020007247d0100d00c0802c0180fc04034030200b0041f0024000100d608030200b0041f8000000100d00cc102c01131c001f404034030201802c01800004034033dc5e02c0107e0000100d8300802c0109c1f8000000100d0200b09c1f161c000a8040342d00c0802c1f8
  | 8, 2, 7 => 0x34030200b1101b07dc00000620100d00c0802c1f7000049680d00c0802c0107e000000040340802c0109c1f700004034033040b0044307e0001f4043840d00c0802c01800004034030222802c4407e0000100d00c080045307c098000000100d17c5e02c0107dc000100d00c081780b1101f800004034030200b004b907e000000040345d00c0802c1f700132034030200b0041b07e00006404034030200107c0980000400c3e0200b0045307e000000040341e00c0802c1f7
  | 8, 2, 8 => 0x10030200107c00025c0031404034030200b07c5880000400cc10200b0045307e0000118e034030200b0041f8000040340802c0109e4107e0000100d048030200b07c5880000400c083800b0041f0020000000400c0802c1f000267000000100302c0110c5307dc000100d07803020011d41f800004034033040802c8c07e0000100d00c080041b07c09800004034030200b1101f02a0000100d00c080047507c4c8000d50100d00c0802c1c07e000010c900c0802c0114c1f8
  | 8, 2, 9 => 0x40341200c0802c0107e0000111a00c0802c0107c008000001a404034030200b07dc00010c9034030200b004008000040340302c0110c1f04e0002700400c0802c0107c008000c60100d00c0802c0107e000034030200b0045306c1f800004034030200b0041f90a000010030222d02c0107c0080000400c490200b0045307e0000105f00c0802c0114c1f80003f0100d00c0802c4407e000010e1034700200b0041f800019034030200b0041b07e0000100d0780802c0109c1f8
  | 8, 2, 10 => 0x40340302c0110e2907e0000125d034030200b0041f80000400c0802c013b85307e0000100d00c3e0200107c0980000400c088a00b0041f002000010030205e02c0107c0080007d0100d00e0c0200b0060000007d0100d00c0802c58700004034030200b1102707e0000100d6ec1e00c0802c1f80025c0100d00c0802c0107e00000004034030200b1a81f70000d00c0802c0106e1607e000010030200b0041f0009480000496c0d00c0802c0107e0000100d00cf70200b0701f8
  | 8, 2, 11 => 0xd50100d078030200b07e0000100d078030200b1a81f800004034030200b2380107e0000100d4a4030200b1101f80008d0100d00c0802c0107e0000100d978030200b0041f8000043240d00c080dc0107e0000100d5f4030200b0041f80000400c0802c0107c0002a0000100d00c0802c8e07c13800004034030220f02c0107e0001a4040341e00c0802c1f800004034030200b0041f0da0000100d00cf70600b0041f80000000c0802c0106c1f001c00010030200b0045307c138
  | 8, 2, 12 => 0x4348032600802c0107e00000004034031bc0b0041f7000d50100d0200b0042707e0000100d00c080600b1101f80002a0100d00c0802c4307e000034030222002c0106c1f80003f010030200b0041f00200000004034030044307c0970000d00c0802c0168c1b07e0000100d348030200b07c5880007d0100d00c0802c1c07e0000007d0100d00c0802c0170002a30004034030200b07e000010c9034030200107c098000d50100d00c080047507e0000100d00c0802c019141f8
  | 8, 2, 13 => 0x4034030200b0041f3da0000100d00c490200107c0980007d0100d078030200b0060000000400c080045307c097000040345f00c080041f0260000100d00c0802c900041f8000044680d00c0b0044307e0001f404034030200b0044c8000250100d00c0802c0107e0000000400c0802c012e41f70000d00c3e0200b0041b07e0000100d00c0802c0104c008000040365f00c0802c0107e000011aa034030200b0041f80000400c083800b0045307e0000100d00cc10200107c098
  | 8, 2, 14 => 0x4468030200b0045307e0000100d00e2802c0110c1f8000c9034030200b0041b07e00098004034030200b0041f800004034030200b07c00162000000c0034030200b004137000000a804034030207507dc00010e3034030200b07c5880002a010030200b0041f002000010e1034030200b1101f8000040341e00cf70200b07e000010030200b0042707c00800004034d200c0802c0107e00030004054030200b0041f8000000100d1c00802c0107dc00000040342d00c0802c1f7
  | 8, 2, 15 => 0xc0802c0114c1b07dc000345f00c0802c0106c1f800004034030200b0041f0020000100d00c0802c014881f8000000100d00c0800400025c000100d00c086f80b0041f80000400c088a00b0045307e000010030205e02c0114c1f800004034030200107c13026000034033040802c0106c1f8000044a4030200b0041f0020000100d00df10200b0041f8000000a8040340802c2707dc000100d3dc0802c0109c1f8000000340302c0110c1b07dc000100d348032fc0b0041f8
  | 8, 3, 0 => 0xc00100d00c4802c0107e0000fc0400c0802c0114c1f80000403403020e00041f0260000100d00c0802c0107dc380007d0100d0200b0042707e0000a804034030222402c1f80007d0100d00c080047507e000010030200b0045307c0a800004034c10209f02c0107e0001f4040341e00c0802c1f800000010c900c0802c01001c00010030201802c0107c0080000d00c490200b0041b07e0000fc040340302c0110c1f8000040366100c0802c0107e000000c6010030200b0041f7
  | 8, 3, 1 => 0x40340f00c0802c0107e0000100d8c4030200b0041f8000c50a804034030200b07e00030004034030200b0701f8000d50100d00c6f02c0107e0000100d00cb40200b0041f8000000100d1ec030200b07dc0001132034030200b0041f80000d00c0802c0106c1f04e000010e3034033dc080041f80002a0100d00c0b0044307e00001262034030200b0041f800004384030200b0041f0020000a8040341200c0802c1f800004034030200b0041f7d20001f4d50100d00c0802c018
  | 8, 3, 2 => 0x940400c0802c0107dc000007d0a804034030200b7000000a804034030203a07dc0003403020e002c0106c1f80007d0100d00cf70200b0060000000400c0802c0104c0070002a0114e034030200b07e0000100d00c0802c0107cca800004034030200b14c1f1620000111a034030200107c0980000d00c0802e2a0041b07e0000a80400c0802c0114c1f8000040352900c0b0044307e000010030200b0042714c1f8000190100d00c0802c1f1620000100d00c0802c1c10c1f8
  | 8, 3, 3 => 0x2640100d00c0802c0107e000010030222802ce50041f800000034030200106c1f025c0030004034140200b0041f8000190100d00c0802c0107e000010e3034030200b0040e800004034030200b1101f1320000100d348030200b0d01f8000040346500c0802c0107e0000112900c0802c0114c1f8000040340398c0802c0107e000010e1034030200b2201f8000000100d00c080707507dc000100d00c081780107c098000000100d00ce70200107dc000100d00c0802c1b07c588
  | 8, 3, 4 => 0x4034030200b0041b07e000000d40100d00c080041f70011a034030200b0041b07e0000109500c0802c0107c008000043840d00c0b0044307e00001266034030200b0041f80000400c080600b0045307e0000a804034030200b3781f800004034030200b0045307e0003000403403020c70041f8000000100d0200b0702707dc00010038300802c0107c008002650100d00c0802c0107e0000000400c0802c1f0005870000d00c3e0200b0041f04e0000100d00c080041f028098
  | 8, 3, 5 => 0x100d00c0802c8407dc000100d00c3e0200b07c588002680100d00c0802c0107e0000100d00c080047510c1f800000010030200b0041f001c00034030222802c0106c1f800004384030200b0045307e00001267034030200b0041f80000d00c081780b0041b07e0004d804034030200b0041f8000000000400c08004000258003000403403020011d41f8000c00100d078030200b07e0000fc04034030200107c098000d50101200c0802c0107e0000a804034d200c0802c1f8
  | 8, 3, 6 => 0xa804034030200107c09800004034030200109c1f026000034030200b0041b07c0a8000c00100d0200b0042707e0000100d00c0802d960041f8
  | 9, 0, 0 => 0xfc04034030200b0041f80100d00c0802c0107c0a80000d00c0802c0106c1f70100d00c088a00b0041f80100d00c081780b0041f80111a034030200b0041f800004034030200107c0970100d00c083800b0041f80100d00c0802c0107c1380100d00c490200b0041f80000400c0802c0114c1f70100d17c030200b0041f80100d00cc10200b0041f8000040340302c0110c1f7010c9034030200b0041f80100d00c3e0200b0041f8
  | 9, 0, 1 => 0x30004034030200b0041f800004034030200b0701f71f404034030200b0041f80002a0100d00c0802c1f70100d00cf70200b0041f835404034030200b0041f80100d078030200b0041f80100d00c0802c0107c4c800004034030200b0041f70100d00e0c0200b0041f800004034030200b07c587010e1034030200b0041f80100d00c080600b0041f80100d4a4030200b0041f80a804034030200b0041f80100d00c0802c0109c1f8
  | 9, 0, 2 => 0x100d00c0802c0114c1f806404034030200b0041f800004034030200b1101f70100d00c0802c0107c008010e3034030200b0041f80100d348030200b0041f80100d00c0802cde0041f80007d0100d00c0802c0170114e034030200b0041f831404034030200b0041f80100d048030200b0041f80100d00c088900b0041f8000040340802c0109c1f70000403403020011d41f7000040341e00c0802c1f70100d00c0802c0110c1f8
  | 9, 0, 3 => 0x400c0802c0107c0070100d00c0802c0106c1f8
  | 10, 0, 0 => 0x4034030200b0041f7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7800000000000000000000000000f0f33000000000000000003fe07ff9dc00000000ff01ffffe000000001ffffffff80000fc000001fff80ff000fc03ffc780007fc0fff3b807f80001fe1bf8e3001e6665bb3332b2caccaf40001fffc000000000000000000
  | 0, 1 => 0xe38000000fff0c0003ffe800007ffff0f3b800000000000000003fff800003ffffc000fffe1fffe00f3332ddfe001f806650a0000e381e1e77f0f0cf3cfc32e7e000000fffc00000000000000000038e07879dc000000000000007e1f803fc0f001fe007e7f86f
  | 0, 2 => 0x780000000000000000007fff803c000007fffffffe000000003fff800003ffffc00000001f8000003fff01fe001f8000000ffff000000000000000000000000000000000007ffff800000003f000000000003fc003f00fff01fffffffc000000000000000000
  | 0, 3 => 0xfffffffffffff00000000000007fc6003cffff77fe657f95ffffc0e000007f81a0033000c8ff0de38e7ff0cccd226666a69a99a850000fffffffff000000003ffff81f87e00ff03c007f801f9fe1bffffff007f81e3ffffffffff0de07e000000000001fe007e00000
  | 0, 4 => 0x3fffffe0007f00fff03fc00380000003c0000000000000000003fffc0007fffffffffffffffffffffe00f3ffffe00000000000000000fc01fe000000000003fc078000003ccccb7000000001995e80fc00007f81a003fc00fcff0de00000003c3ccde1e19e79f865c
  | 0, 5 => 0xfc00000199900ff000fc03328500000000ff000000000001fe03c000001e000003ffffc000ccae1ffffffff332dc0000000000000ffff00799996e00000000000007fff803ccccb77ffffffff995e8000001e000003ff328000fffe00001c703c3ceffe0000007ff80
  | 0, 6 => 0xe381e1e77f0f0c0003c3287ffffe00ff03c00000000000003f003fff8001fffc003f00000e1c71800f3332dd980019006650affff00000000000000000000007fff803ccccb700000000000003800001e6664033332b200ccaf4000000f000001ffffe0007fff0
  | 0, 7 => 0xffff0001fff80fffffffffffc7fe000000000007f8007e00000000003fe07879dc03fc0000ff0c1c71800f3332dd999959656657a0000e381e1e77ffffff3cfc32e00000000c0c337878679e7811600fc00006601a003fc00fccc0d5fffe00f3fffdc0000000000000
  | 0, 8 => 0x38c00780006e00cca032800387fff803cfffffe66657fff995fffffc00000000003fc00fc00000000000f0000019999400066570fc0f03fe01f87ff00ffc0c03c87fff803c000000000000000000000038e07879dc03c00000f0081c71800f3332dd9999400066570
  | 0, 9 => 0x7800000fffffffffffff800071c0f0f3b800000000000000003fff80000003fc0000ff0c007e1f803fc0f000000000000000000fffe0000000000fffc0007fe00003cfffc07fffffe01ffffc0000000000003fc000000fff0007e1f803fc0f001fe007e00000
  | 0, 10 => 0xffff0079fffeeff000fc03ffc7800071c0f0f3b800000001e19738e3001e6665bb3332b2ca000000001ff0000001e1ff80007fe70ffff0001fffff00000fffc0007fe000000000007f8007e00000038e3001e6665bbfffff2caccaf40001f803fc00001fe00007f86f
  | 0, 11 => 0xfff0fc01ffff8ffff0fff3fff780000000ff000000000001fe03ffe3001e6665bbff32bfcaccaf407e007fc03f0e01fe007e007900000007800000cccca000332b800007fc300008fffffffffffffc0fc3f007f81e003fc00fcff0dfc71800f3332dc0000000000000
  | 0, 12 => 0x181866f0ffcf3cf323c7fff8000000007fffffffe00003fe30000000003ff32bfca0000007e1f8000000001fe007e000000000e38000000f0f0c0003c3287fff803ccccb77fffffffe000000fc00006601a003fc00fc0000000000003030cde1e19e7980000
  | 0, 13 => 0x3f0fc000000000ff003f3fc307fff8000000007f8007e0000003fffc01e7ffffffffffffffffffc71800f3332dd999959656657afc00000199900ff000fc03ffc50039ffc3000088019a806a00003fffc01e7fffbbffffffffffffe0001fffffffffffffffff80000
  | 0, 14 => 0xe000007999900cc000c80332850000003c000007fe650001fffc3fffc71f8786203c3cc30c0f347fffffffc0000000001fffffff0ff800001fffeeffcc8ff2bffff800071c0000007ffff8001e19400003fff800003ffffc000ccae000000003fc001fe0000007ff8f
  | 0, 15 => 0xfc000079fff80ff000fc03ffc7ffff8000fffc0000000000000000000000000003fffffffffffffff1800f3fffdc0000000000000ff8c0079fffeeff000fc03ffc7800071c0f0f3bfffff80000000000038e07879dc00000000f001807000003330dd819918656647a
  | 1, 0 => 0xe381ffe7700000000000007e07ffff33fcbff807fe0667e57f00001e666403ffffff00ccaf40001ff0c000006666a00019a80ffff0079fff8000000000000007e07fe0000fc3807f87e07fe18000000007fffffffffc0000001ff8000003fff01fe001f807ff8f
  | 1, 1 => 0x7800000fffff000332b87fff803ccccb7666656595995eb8e3001e6665bbfffffffffffffc71800f3332dc019800646606a0000e381e1e7700000000000007fff803c00000666650001995c3fffc01e6665bbffffc000ccae0070000f3300d1999940646657a
  | 1, 2 => 0x7800000fffff0003ffc00e39ffc33334880000000000003f003ffffffe03fc003f00fff1e00000000000000000000000000fc000079fff80ffccafc03fffffe000000fffc0007ff81fe001c000000006061980000000000001ff1800f3fffdd999959656657a
  | 1, 3 => 0xfc000001fff80000000003fc0781f8000000000007f801f9981800000000000003c3c33cf3c08a1fffffffc00001ffffffff800000000000000000000000000000001c0003ccc034006600191981a8000001e000003fc000000fff000001fffc00001fe0000007ff80
  | 1, 4 => 0xffffff87fffff00000fffc0007ffff803cffff77fffffffe0000000038e07879dfc3c3000000001c71800f000001999959656657003f0fc01fe078ff00ffc0c03c8000071c0000000000000000000000038e07ff9dc00000000ff01e0001ff0c000000000000000000
  | 1, 5 => 0xff8666691ffffffffffffff1c6003ccccb77fe656595fffeb8ff001e6665bb33feb2feccaf40001ff03c3cee00000000000000000e381e1e77f00000003c3007fff800000000000000001ffffc000001e0000000000000000001fffe00f000001ffffffffe6570
  | 1, 6 => 0xffff0001ffffffffff0003fff800007000f0c3b7878679e7e1173fffc01e000003fffffffffffe007e1fffffc0f001fe007e7f86f0000fc000000000000000000007fc6003cffff77fe657f94000038e3001e0000033332b2ca0000007fe0000000fffe00007ffff80
  | 1, 7 => 0x3f0fc01fe078000000003fc07fe000000fffc07f8007e019942bfffc01e0000000000000000001c71800f3ff2dd999959657fd7fffff000000000ffccaff28000000007fc33334880000000066a140003fff80000333328000ccae0000000f000001ffffe00000000
  | 1, 8 => 0xe381e1e77f0f0cf3cc000000007fff000007fffffffffffffffff8e07879dffffffffff0cb80000000000001fffffe79800000000ff81e1e77f0ffcf3cfff3e00007fff000007ffff9a6bfffd7ffffffffffffc03fc00fcff0dffffffffffffffffffffff80000
  | 1, 9 => 0xffff1c7e1e1880c0c2082030910000003c000007ffff8001fffc38ff001e6665b80000000000001fffe38fc3c31000000000000000000e381e1e77f0000f003c3067fff8000fffff80000000000003fffffffffffffffffc000fffe00001c703c3cef8181186160458
  | 1, 10 => 0xe381e1e77fffffffffc32e71c6003cffff7666656595ffffffffffff800003fffffffffffe00001c703c3ceffffffffffffffffff1c7e000000f0f30c303cd07ffffffffffffff8007e01ffe3f8ff001e6665bbfffff2feccaf400000003ffffffffffffffffff
  | 1, 11 => 0xfc0f0001fff80ff00ffc0fffc7fffffffffffffe66656595995e800038e07879dfc3c33cf3ffffffffe00f3ffffe00001fff8000f0000000181866c0c08c30b022c000071c0f0f3bfff8679e7fff73fe3001e7fffbbc3023cc2f0cb8000000f000001999959656657a
  | 1, 12 => 0xe381ffe77f0f0cf3cfff2f80000000f0f3be060479e7811700003fff800003c3c30000f0ca1c71800f3332dd81811861604580000ffffe1e77ffffff3cffffe7ffffffffffff8000000000003c0fc3fffff81e3ffffc0fcffffe0001f8000000001fe00007f860
  | 1, 13 => 0xfc00000000000fffffffcc00007ffffffffffff800007ffe0003ff03c0ff807e1ffc03ff0300001ff1800f3fffdd99995fe56657f03f0ff87fe6f900ff003f3fd77800071c0000007878679e7e1940000001e7f800333328000ffafe0001fffc00001ffffffffffff0
  | 1, 14 => 0x3f0ff81ffe7ff0ffcf3ffff3f81f87fc0fff3f8000000000000000038e07879dc03c000f0f0099fffffffffc0f00000000000000ffff00799996effccaff2b32bd00007fff00000000000001fffc3fffffffffffffffffc00000001f81e0003fff0ffe001f81fff8f
  | 1, 15 => 0xff81e1e77ffffff3cfff3e01f87e00ff03c007f801f9981abfffffe1fffffc00003fff3351e07e00003330dde1ff9e7fe647a0000e381e1e77ffffff3cfffee0000003c000007ffff8000000000fc3f006601a003fc00fcff0d40001ffffffffffffffffffffff
  | 2, 0 => 0xe38c00799996efffffffff32bd7fff8e3f000c407879861800683fffff007ffffc03fc3fffff0de07e00003fc0f00000007e0000fe38c00799996e00000000000007fff80000f0c47ffffffffffffffe3001e6665bbfc003f0000001fffe000000001ffffff8000000
  | 2, 1 => 0xff87e7ef7f0f0cf3cfcf6e8000003cc0c33666656185995e00003fe1981844cccd4c31335080001fffc00001fe0000000000003f0fc01fe078fffffffffffff8000000000000007f801f9fe1bffe3001e7fffbbffffffffffffe0001c703030cde1e19e79f8658
  | 2, 2 => 0x7800000c0c08000302287fff8e3f0f0c40007800181e08c00000007ffe0000000000fff1e0001ff0fc3cefe7e7be79f9edce38c0079ff96e00000000000000e01ffc333348998029a0266a140003fff800003fffc0000fffc1ffffffffffffffe0000007ff80
  | 2, 3 => 0x7800000cc000000332800e39ffc333348998001a0066a178ffc01e6665bb33fff2ffccaf5c71800f3ff2dc000000007f80f000000798186600000000000007e007ffffffc07fffffe01ffffc00038e07879dffffffcf3ffff8000000000000001ffe07f80070
  | 2, 4 => 0xffff0079fffffffccaffffffff800071c0f0f3bf87867fffe197c01cffe1800044cccd4d353350a07000003ffcdde1991e657fe7f0000e381e1e77f0ffcf3ffff3fffff800000000666656594000038e3001e6665b8000032ca00015fffe38fc3c310001e618600023
  | 2, 5 => 0xe38cffff9996e0000000000000000071c0000007878679e600003f0000007ffffffc003f00fff1ffffe00f3332dc01fe007e6606afc0f03fe00000ff00ffc0c03c801f80000000007fffff9fe00003f0038e07fffdfffc33ff3fffbe07e1fffc000f001ffe07e00070
  | 2, 6 => 0x3f3ff87fe07900ff503f7fc37ffff8000fffffffffffffe0003ffffc00000000000003fff00001fffe00f0000ddffffffff80070ff8c00799996efffffff2b32bd00007fffffffffffff8001ffffc0003fff80000000000000fffe1c71800f3332dd99fff97fe657a
  | 2, 7 => 0x7800000cccca000000007fff803ccccb77ffffffffffffffffc01e6665bb33feb2feccaf4000000f0000019999400066570fc00007800000ffccafc0332b801f87000fc03c007f801f9f81b80003fff800003c3ff0000ffce00001ff0cccd226666a69a99a85
  | 2, 8 => 0x7800000ff0000003ffc07e007fc3fffc8ff8007e01ffe3fffffffffffffc03fc0000ff0c0071800f0000dc0000000000000ffff0001fffff0f0f3fffc3cd781c0003ccccb7006600191995e871cffe1999a4400cd4d350000a0001fffc00001ffffe0007f860
  | 2, 9 => 0x3ff00780006e00fff03fc003871c67fffcccb77ffffe595fffebf1cffe1fffe47fc003f00fff1fc71800f3332ddfffff9657fffaffff0001fffff00000cb28000500007fff000007ffff8001e1940000001e60619b030230c2c08b1ff1e00f333fdf99995fe5e657a
  | 2, 10 => 0xfc01fe078000000003fc37f1c67ffffcfbf8000000000000000038e07879dfc3c33cf3f0cb9f80000f3fff000000000000000ff8c00799996efffceffef32bd7fc67fffffff77ffffff95ffffc0003fff800003ffffff00ffffe0001fffc0000001fe000000000
  | 2, 11 => 0xffff0001fffffff000ffffffc7fe000000fffc0000007e000003ff03001e007e1bfc02bf0200f21ff1800f000001ff995fe57fff01c73ff86666913030430c4c1027fc7803ccccb77fe67ff97995ebfffc01e7fffbb3332b2caccaf5fffe000000001ffe19ff980000
  | 2, 12 => 0xfc0003fe01f80ff00ffc0003c87e0781ff00fc3ff8007e0001e03fffc0007ffffc00003f000001e0001fffc00001ffffe07e7ffffe38c00799996eccccaffff32bf8000000000000000000001ffffc0003fff800003ffffc000fff000001c703c3cefe1fffe7ff867c
  | 2, 13 => 0xffffff3cffffe7fff803ccccb77878679e781163f003ffffffe00000000000000038e7ff0c000006666a69a99a800000e381e1e77f0f0cf3cf022c7e07800000fc3800007e06000038e3001e6665bbffffc00000001c7fe00f3332ff9999597fe657a
  | 2, 14 => 0x3fffc01fe07800fff03fffc37fffffffffffffff8007e0000003fe3001e6665b80000000000001fffe38fc3c3101e00018007983ffff0079fffeefffffffff32bd7fff8e3f0f0c40000006181e68ffffc0007ffffccccd7fff3351ffffe38fc3c3101e1e6000079a0
  | 2, 15 => 0xfc00ffffffff700000000000000000003c00000666650001995c00000000000003ffffc000fffe1fffe00f3fff01fffffffffffff0000fffe00000000000003fc007fff803cffffffffffffff995fffe3001e7fffbbffffffcaffffe0001ff03ffcffe1e19e79ffe7f
  | 3, 0 => 0xfffe00000ffffffc0ffff800000000c0c33606646185991e00003fff800003ffffc0fffffe007e1f803fc0f001ffe07fff87f03fffc01fe07f00ff003fffc37ffff8000000007ffff8000000000003ffffffffffc03ff03ffffe07ffff0c000fe0066a07f80000
  | 3, 1 => 0xfffe00000fffff0003ffff80000000000007fffffffe0000000000ff807e1c0000000000f200001fffc00001ffffe1867fff3e38c00799996eccffacbfbfebf80007fff000007fe650001fffc0000001e7fffb800000000ffffe0001c703c3cefe1e19e79f865c
  | 3, 2 => 0x73ff860001100fff03fc003871c67fffcccb7666656595995ebfffc01e7fffff3332b2caccaf5fffe00f3fffddff995fe57ffffffff0001fffff00000ffffffff80007fff000007e7e70001f9dc00fc3f007ffffc03fc00fcff0dffffe00f3332ddf9f9df7de657a
  | 3, 3 => 0x799996e000000000000000007ffffffff800000001fe1bc00038e07879dfc3023cc2f0cb80001ffffffffe000000007ff8f0000ff860000000335000000000039ffc30000880000000000003fffc01e6665bbffffffffffff5ffffff0fffffe0066bfff8000f
  | 3, 4 => 0xfc0f007801906ff00ffc0c028871fe003cffcbf6666565fd995fc0003fe18000440000000000000000000f3030cdfffffe79e6578fffffffffffff000000003fffff1fe003ccccb77e7ff7dff995ebfffc000000003ffffc0fc000000001ff03c3cefe1e19e79f865c
  | 3, 5 => 0xffff000000000fffffffffffc001c0003cff0347fe650191ffffc01cffe1800047fffffffffffffc71800f3332ddffffff7de657ae38c00799996efffffcb2bfffd7fffffff000007ffff8001fffc00fc3f007fffe003fc00fcfffde0001ff0cccd220000000000000
  | 3, 6 => 0xe381e1e77fff0cffcfffef81ff80000003f8000001fe00003fffffffffffffffffffffccaf40001ffffffffe0000000000000ffff0001fffff0000003f00007ffc6003cffff7006600191fe1bffffc01e6665bb3332bfffccaf407e000f3300d1ffffe07e6657a
  | 3, 7 => 0xe38c00799996effccaff2bfffffffffffffffff800000001fe03c00000007f800003300000ff0de0001c703c3cefe7e7befbf9eddfffffffffffffffccaff2bffffffffffc3000007fffffffe66a0071cffe1999a4400cc00343300a0001ff0c000000000000019a80
  | 3, 8 => 0xfc000079fff80cccca000332b87e00003cffff77f8007e01ffffc00038e07879dc00003cf300018000000f000001ff99400066570ffffe381e1e7700000000000007fff8000000007fffffffe001c3fffc01f8786203c00c30c003060001c703c3cefffe1fff9f87dc
  | 3, 9 => 0xfc000001fff80ff000fc03ffff8000003ccccb7606046185995ebfffc00000000333feb2fe00001fffff8f3ff2fdffffffffffd7fe38c00799996eff0000003ffc07fff803cffcb77ffffffffff5fff0000007ffe03ffffffffffffe0000000000001fe001f807ff8f
  | 3, 10 => 0xffff000000000ffff0fff0000071c6003cfffffe66656595995fffffc000000003c3ff3cff0000038e7ff0cccd220000069a99a85e38c000000000fffffcb2800000e39ffc3003489999a9a6a00a038e3001e6665bb3f3ef3cecfbf7fffff803fc0f001fe007e7f86f
  | 3, 11 => 0xfc000001fff80ff00ffc0fffcf8e39ffc3333489999a9a6a0000001cffe1999a4400cd40353350bf801ff0ffff01fe66bf807ff8fe3fc000000000ccffacbf800000000003ccccb7666650001995e80003fe1999a4400000000ffffe0001ff0fffffe0000000019a8f
  | 3, 12 => 0xffffff8666691ffffffffc00007fff803c0c0840787986181848bffffffffffe000000000000001fffe00f3332ddfffff9656657a0000e381ffffff0f0cf3cfc32fffff8000000007fffffffe01e400003fff800003ffc30000fffa007e1f803fc0f001fe007e7ffff
  | 3, 13 => 0xe38c00799996eccccacb2bffff80387fc3330081999a806866a1401c3fe0199844c0cd0c353340bfffe38fc3c3101e1e618600000ffff0001fff80ff000fc03ffc781ffffff00000007ff81fe001c00000000000003fc03ff0300f21c71800f0000000000000000000
  | 3, 14 => 0xfffffc01ffff8ffffffffffff780007fff0003f800000000001c00000000000003ffffc000fff0007e1fffffc0f00000000000000ff8f007f999eecfccbcf2b32fd7fff8000fffff807fffffe001fc0fc3ffffffffc03fc00fcffffe0001f803fc0f0000000007f86f
  | 3, 15 => 0xfc00e381ffff7000000000000001ffffff0003f807ff81fe00003fe3001e7fffbbff328000fffe1ffffffffffffe00001ffffffff00000079e1e66ffccaf30bfffe7fff8000fffffff807fffe01e7c000000000000000003fff0001fc71800f3332ddff99ffe5e67fa
  | 4, 0 => 0x3800001fe068000000003fc07ffff8000fffff8000079e600033800001e6665bb30003200ccaf407e000f00000199ff407e66570ffffffffe1e7700000000000007fffffffcccb77fffffffffffe80003fff80000333fe8000ffae1fffe0003ffffe00001fff80000
  | 4, 1 => 0xfffffffffffff00ff003f0000000007ffffffff807ff81ffffffc0000000000003fffffffffffe1c7f9f8f3ff2fd99ff597f7fd7ffffffffffffff000000c300001f1c6003ccccb700000000000000000001e00000333328000ffae1c71800f3332dc000000006657a
  | 4, 2 => 0xfc00fffffffffff000fc03ffff80000000fffc0000000001ffe3c000001e00000333fe8000ccae1c7f800f3332dc01fe007e00000000000780000000cc0000330307fffffc300008ffffffffe00003fffc0007ffe03ffffffff00001fffe00f3fffddfffffffffff8f
  | 4, 3 => 0x3fffffe0007f00ff003f0003001f87ffffff3f80000000000003fffc000000003ffffffffffffffffe00f33f3dd999959e76657b0000e381ffff7f0f0cf3cfffef80000000fffff8000000000003c71cffe1999a44cccd4000335003801ff0cccd006666a68019a85
  | 4, 4 => 0x3333534d4cd42fe007fffffffbfffffffe7fffffffff8fe7e7dfffffffffffcefdc719c7f3f3efff9f9df7dfe77efff0ff81fffffffffcffffffff81ff800000000007ff81fe00003fffc0000786200000030c000060001fffffffffe1e19e79fffff
  | 4, 5 => 0xffffffffffffffffffcb2bfffd7fffffffffffffe7e77df7f9df80003ffff879dfc3c33cf3f0cb80001fffffc001ffffe0007ffffffffe381e1e77f0f0cf3cfc32e71c67ffffffffe66656595ffffff03c000000003fc03ff0300001fffffffffffffe1e19e79f865c
  | 4, 6 => 0xe3fcfff9fff7ffcffefbffffbffffffffffffffe67fd65fdff5ffffff8e07fffdffffffffffffbe07fffffc000fe0000000000000fc00fffe00000ffffffc03fff87fc671fcffffffffe77ff7ffffffff3f1e7ffffbfffebffeffffe000038fc3c31000000000079a3
  | 4, 7 => 0xffffffffe1e77ffffffffffffe01f871c0f0f3bf87fe79ffe1973f03c01f8006003c00c3000030000000000000001e1e6186079a3ffffe381ffffff0f0cffffc32ffffffffffffffffffffffffe1bfffffffffffffffffffffffff1e3806070c00d026600a68080280
  | 4, 8 => 0xfc7800000ccffa0003feb87fff8000000007878679e60000000000ff800003fc03c00000f2007fe38fc00010001e60060002003f0ffffffe7fffffff3fffffffe0781ff00fc3800000000000000003fff80000003ffc000000e007e1fffc00001ffffe07e7fff0
  | 4, 9 => 0xffff0001fe000ffffffffffc078e39800033348800001a6a000140fc0000000003c3ff3cff0000007e0000000001ffffe07e00000e3fcffffff97efffffcbfbfffffffffffffffffffffff9e7ffff3fffffffffffffc3ff3cffffcfff800000000001ffe19ff980000
  | 4, 10 => 0xfff0ffffffff8ffffffff3ffff81f87fc0fff3ff878679e7e1973fffff00000003ffffffffff0c1fffffffffffffffe19ff9fffdffffffffffff80ffffffffffffffe0071c0ffffbf878679e7e19738ff3f1e7fe5f80000000000001f801fffffff01ffffe0007fff0
  | 4, 11 => 0xfc0000000fffff0003fc307ffffffffffffffff87ff9fffbff000000000003ffffff0000001fffffffffffffffffffffffff0e38cfffff9f7fffffffbefffff7fffffffffffffffff81f9ffffff0000007ffe03ffffff00fff1fc7f9f8f3ff2fd999959656657a
  | 4, 12 => 0x3f0fffffe078fffff0003fff87ffffffffffffffffffe01ffffffffff007f81e3ffffffff00001fffffffffc0f1fffffffffffffe38cfc799996eccffacb2bfebd01f87e00ff03c7ffff81f9fe1bff0038e07879dfffc33ff3f0cb9ffffff03ffcffffffffffffe7f
  | 4, 13 => 0x1ffffffffffffffffffffff865c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x924afffeaabaaaaaaf0002abf8124af1c4f0f3bd0506514741941bfd7fe67ff9ffd7ff3fffffcffffff248aaa8abffffffffaa80ffd204923fff80ff550fd73ffc7b7faffccfff3ffaffe7fffff9ff8e3093e6665bb3332b2caccaf52495fffd557555555e000557f0
  | 0, 1 => 0x9000ebaaaaba2fff5c0003ffe85b6ffffff5fffd5557d14755fc2492bfffaaaeabffffc000fffe1ffff6dfbbbaffffffffffeed7f2495e389e1e77f0f0cf3cfc32e7e902491fffc055000500155e0092578e27879de828328a3a0ca097e1f823fc0f0abfe0bfe7f86f
  | 0, 2 => 0x924ab6fc8892aaaaaf000222b87fffdb7eeeebffffffffffbb5fe492bfffaaaeabffffc000fffe1fa409247fff01feaa1fae7ff8fffff924555455aaaafa28c000049254922000007ffff8000aa003f481248fffe03fd543f5cfff1ffffffffffffff5555f451d57f0
  | 0, 3 => 0xfffffffffffffaaaafa28eabf87fd636fdffff77feed7fbdffffd2e81b047f81a1577417dcff0de38e7b60cccd226666a69a99a8500006dbaaabaa000000002abf86dfd7f2aff03c7ffffaff9fe1bffffff957fd1f7ffffffffff0de97e12002a80a0abfe0bfe2a80f
  | 0, 4 => 0x2dfb6dc0007f00aaf028c00384104127c44495444450001115c1b6d400055515555543fff5501fdf7a49f3bbaff11115451c45704b60fc11fe02855ff05d73fc378000125c44495000000001115c12fc3f047f81e157fc17fcff0de492bc713c3cefe1e19e79f865c
  | 0, 5 => 0xfd200021ddd00ff550fd737687ec902491ff5c07faa82eb9ffe3e492adbf2224abffffc000ddae1fffffffffffff5555f451d57f0fffffffffffffaaaafa28eabf87fffdb7eeeebffffffffffbb5fe4821b7eaaaeabff768000fffe1692bd757d7fefffeb9451fffd0
  | 0, 6 => 0x2495e389e1e77f0f0ca28fc3287fffff2affa3ed5557d14754183f4809265550abfd543f5c550ffc71849f3332dd999959656657affff924555455ffffffffd5407ffffdb7eeeebfd5557d147115c38c2093e6664ab3332b248ccaf52495fffd55755ffffe0007fff0
  | 0, 7 => 0xffffdb67fffd5fffffffffffc7fe900000aaa007faa87eb8aa03c9b57fe67af9ffd7ff28a3ffce1e718dbf7777dddd995965777fab6dff3cde1e77ffffff3cfd72e124ad144e0e3bf878679e7a11712fc2d047701e157fc17fcdd0dffffffffffffff5555f451d57f0
  | 0, 8 => 0x28c24d80006e0088a0208003877de927ceeebfe66657fff995fffffe491555157ffffffff5501f041049f1112559999400066570b40f03ee01f87aa00fa00c03c87ffffffffffffd5557d14755fc092578e27879dfc3c328a3f0ca1c71849f3332dd9999504166570
  | 0, 9 => 0x820824f88892adddda5d7376bfdb6ff9e6f0f3bd5557d14741942492bfffaaaeabffffc000fffe097e1f823fc0f00154005055060924afffeaabaaaaaaf5d72abffffb57ffffffd57fffffeb9ffffe4001248aaae03fd540000fff0097e1f823fc0f0abfe0bfe7f86f
  | 0, 10 => 0xffffffffffffffffffffffffff924af1c4f0f3bd05065147419438e3093e6665bb3332b2caccaf40481ff3155455ebff80007fe706db500015545500000fffc0007fe902491fffc07faa87eb9ffe3fcf3adbf6665bbfffff2caddaf496c1f823fc050abfe0bae7f86f
  | 0, 11 => 0xfff0fd33ffff8ffff0fff3fff7a4902400ff0002aaa82eb9fe03ffeb093e7775bbff76bfdeddafe97e12356a97a4abfe0bfe2af9f924afffeaabaaeeeef0003bbf800000000000002aaa82eb8aa03f6fc3f4cffafe3fffc17fcfffdfc71849f3332dd1111504144570
  | 0, 12 => 0x26d5b699c9c7ff5ffcf3cf763e7fffedb3fffeafffffffffffe3ffeb0010555113ff76bfde5501e97e1f823fc0f0abfe0bfe7f86f2495e389e1e77f0f0ca28fc3287fffdb7eeeebffffffffffbb5fd2fc2d047701e157fc17fcdd0de492b4513838efe1e19e79e845c
  | 0, 13 => 0x4bf0fc11fe07855ff05ff3fc37ffffc922aaa2affffffffeaa03fbef493e7775ff7776bfffddaffe79d6dfb332ddddddf9656657afd204923fff80ff550fd73ffc78029c9020000880112804200003fffffffffffffffffffffffffe0000db7555754aaaa0bae7ffff
  | 0, 14 => 0xe30824f99992accccac92332bd49257fff555d57ffff8001fffc36da871d8786203c3cc30c0f346db6adb77ffffe00001fffd57ffffa46dbbfffeeffdd8ff7bffffc92579e6505117ffff8001eb942492bfffaaaeabffffc000fffe1b2409247fd701feaa0bae7ff8f
  | 0, 15 => 0xff286dfbfffaaffddafd73ffffffffedb3fffead5557d14755e0000000000000015554175c5501fff58dbf7fffdd55115441557f0ffac6dfbfffeeffddaff7bffffdb6ff9e6f0f3bfffffd147eb94092578e27879dfc3c33cf3f0cb8c7084933330dd899919656647a
  | 1, 0 => 0x6db5eb89ffe77a0a0ca28eab285a07a5f711fc3d5007d00645e43fdaadbf7774abffffff5cddafe2085b60c445006666a00019a80fffffffffffffaaaafa28eabf81322fe0855a16aaff85007fe182492a491000003ffffc00055001fed5b6cffff01ffffffae7ff8f
  | 1, 1 => 0x924afffeaabaafffff0003fff87fffdb7eeeebff7777f5d7995eb8e3093e6665bb7776b7deddaffc71849f3332dd999959656657ab495ebabebff7aaa0ca28eabe87fffdb7eeeebff7777d147995c3fffedbf7775ffffffe8a3ddae1871049f3312d5999949646657a
  | 1, 2 => 0x924afffeaabaafffff0003fff80e39ed833334891112904244a03fdabffffffeabffffff5cfffff20009245557015400000055780ff286dfbfffaaffddafd73fffffe902491fffc055000500155e0092568a27071de828328a3808a1ff58dbf7fffdddd995d65777fa
  | 1, 3 => 0xfd204923fff80ff550fd73ffc7a5f85a08ee03c2aff82ff9ba1bc92568a27071dfc3c33cf3d08b9ffffffffffffffffffffffffff924a924400000aaaaf0000000061c4127ccc4b5666652591995ea492bfffaaaeabffffc000fffe12495fffd55755ffffe0007fff0
  | 1, 4 => 0x6db500015545500000fffc0007ffffffffffffffffffffffffffc92578e27879dfc3c328a3f0ca1c71849f3332dd999959656657a4bf0fc11fe07800aa00282a830124af1c4f0f3bd0506514741941b6d7ae27ff9dfd7d73fffffcbe2085b60c445004444a00011280
  | 1, 5 => 0x490222280555505d71dd47f9c636fddddf77feed6595fffebaff2d3e7765fb77feb7feddafe4dabff33d7cff41559451d56702495e389e1e77f0f0ca28fc3287fffc922aaa2ad5557d146000024821b7eaaaeaaaa228000aafe1ffff6dfbbbaffffffffffeed7f
  | 1, 6 => 0x6db500015545555550a28d5400124af144f0e3bf878679e7e1173ffffffffffffffffffffffffffb7f5fffffd7f5ffffebfe7ffff0240fc10aa02800aa00002a8307fd636fdffff77feed7fbdfffff8e3093e6665bb3332b2caccaf5212a9245557abfeaa0051fff80
  | 1, 7 => 0x4bf0fc11fe07855ff05ff3fc37fe902491fffc07faa87eb9ffe3ffffedbf7775feaaabe8a388ae1d758d9f3ff2ddbbbb5bef7fd7fffff924555455ffffffffd5407800024811114000000000044a02492bfffaaaeabbbbbc000eefe12495fffd55755ffffe0007fff0
  | 1, 8 => 0x2495e389e1e77f0f0cf3cfc32e49257fff555d57ffffaeb9fffffffffcf37d79dffffffffff5cbf6dbf248a828abfffffe79aa80c26d5ff99ebe7ff5ffcf3cfff3e49257fff555d57ffff8a29fffd7ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 9 => 0xdb6a1c761e1880e0e3082038d14104127c444956eeed0001bb5c3aff2d3e7765fa22aaa0a288ae1b6d438ec3c31014146000051a02495e389e1e77f0f0cf3cfc32e36da8000aaa2a80000514600003fffffffffffffffffe8a3fffe0492bc713c3cefc1c19c71f0658
  | 1, 10 => 0x2495e389e1e77f5f5cffffd72ff1c636fddddf7666656595ddfebfffffffffffffffffffffffffe492bc713c3cefebeb9ffffae5fdb6a1c761e1880f0f30c303cd1fffffffffffffffffffffffffffeffadbf7765fbfffff7feddafe0000000000000aaaa0bae2a80f
  | 1, 11 => 0xfd2f4b67fff85ff55ffd7fffc7ffffffffffffff7777f5d7ddfe892578e27879dfc3c33cf3f0cb9df7a49f3bbaff11115fffc457f2495a289c1c77e0e0ce38f022c5a4af5d5f5ffbfffae79e7fff73feb1b7effffbbeb62bcd2faff9041049f111255999949246657a
  | 1, 12 => 0x6db5eb89ffe77f5f5cffffff2f924a9044e0e3be060479e781172492bfffaaaeabebebc000fafe1c71849f3332dd9191586164578b6dfffffebfffffffff3cffffe7ffffffffffffd5557d14755fc36febfffffafebffffd7fcffffe0481f82154050abfe00007f860
  | 1, 13 => 0xffff924555455ffffffffd5407fffffffffffffd5557ffff55ffed03c0fb807e1ea803e80300f21df5849f3bbadd99995fef6657f4bf0fd13fe2f855ff05ff3fd77924af1c4f0f3bf878679e7e19732ca1b3e7fa4ab7776975cffaff2495fffd55755ffffebae7ffff
  | 1, 14 => 0x6ff5ff99ffe7ff5ffcffffff3fb7faffccfff3fd05565147559c092578e27879dfc3c33cf3f0cb9fffffffffffff5555f451d57f0ffffb6fdddd7ffffffffff76bfc9257fff555d555557800155fc3fffffffffffffffffe8a3fffe1fa4a9247fff0bfeaa1faffff8f
  | 1, 15 => 0xb6dfffddebe7fffffff3cfff3e25f87e08ff03c2aff82ff9fe1bdb6d5240dddb5400003fff2251edfeb6d33bb8ffebff9fffeec7fb6dffbefebff7ffffff3cfffee49255b7e444957ffff8001bb5c12fc3f047f81e157fc17fcff0de0000db7555754aaaa0bae7ffff
  | 2, 0 => 0xe38c24f99996eddddadf7b76bfc9250a3b000c405051800000681bfd7f047fd1f557fc3fffff0de93600002a80a000000bfe0000ff3ceb6fd9996eaaaaf820a22b8249000000a0002aaa82eb8aa03ffeb093e7775bbff76bfdeddaffffff248aaa8abffffffffaa80f
  | 2, 1 => 0x2495eb8be3ef7f0f0cf3cfcb6e5146127cc4cb7666656185995e0514f6c1989a44cccd4c31335092495fffd55755ffffe0007fff04bf0fc11fe07855ff05ff3fc3780000000000002aaa82eb8aa03ffeb1b7effffbbff76bfdeffffe492bc713c3cefe1e19e79f865c
  | 2, 2 => 0x820824f88892ac8c8a000322b86db50e3b0f0c40787986181e68d2481248ffae015554175cfff1e69aff71fc7defe7e7be79f9edcebac6cf9ff96e8888a820aaab80a01a5831134091002900244a02492bfffaaaeabffffc000fffe1ffffffffffffffffff451ffff0
  | 2, 3 => 0x820824f88892acccca000332b80e39ed83333489999a9a6a66a178f7edbf6665ff33bbf2ebccaf5d758d9f3ff2ddbbbb5bef7fd7fa28c24f98996e8888a820a22b87fb57ffffffd57fffffeb9ffffc92578e27879dfd7d73cf3f5cb800000000000000000000000000
  | 2, 4 => 0xffbd6dfbfffffffddaffffffff924af1c4f0f3bf87867fffe197c014e48100004444cd45351100adf48db33ffcddebbb1fef7fe7f2495e389e1e77f5f5cffffd72fffffc922aaa2af7777f5d68802b8e3093e6665ba2222b2ca88af496d428a8280100014618600023
  | 2, 5 => 0xf3ceffffbbbeeaaaaf820aabf8124af1c4f0f3bf878679e7e1973f481248fffe03fd543f5cfff1fffff6dfbbbaffffffffffeed7fb40f03ee01f87aa00fa00c03c87fffc922aaa2affffffffeaa03ff6d7aeaffffdfffd73ffffffbe05b56db8000f40155e05000070
  | 2, 6 => 0x4bf3fe15fe07955ff55ff7fc37ffffc922aaa2affffffffeaa03db6d400055515400003fff0001fffff6dbaaa8ffffffffffaa87fffeeb6fdddd6efffffff7b76bfc9257fff555d57ffff8001fffc00001b6eaaaea800000000aafe1c71849f3332dd999959656657a
  | 2, 7 => 0x820824f88892acccca000332b87fffdb7eeeebffffffffffbb5fffffedbf7775ffffffffffddaff24956df911255dddde00066570ff2824f9ddd2affddafd7376bfa5f87a08fe03c2aff82ff9fa1be492bfffaaaeabffffc000fffe000009204445002222028a19a85
  | 2, 8 => 0x92086dfaaabaaffdda0003fff87e902491fffc07faa87eb9ffe3ffffffffffffffffffe8a3fffe0051849b0000dc01114041000706db500015545505050fffc1407a1c0125ccc4b5226602591995e831ce48111104400894d350000b2495fffd55755ffffe0007fff0
  | 2, 9 => 0x2dfb6dc0007f00aaf028c003879e77fffdddf77ffffe595fffebf5cf6c9fffe47fddd7f7dfff1fc71849f3332ddbbbb59656ed7a6db500015545500000ebac000549257fff555d57ffff8001fffc28a3093e6265bb2322b0c2c8af1cf1a49f333adf99995d65e657a
  | 2, 10 => 0x49206c11fe028555505d73fc37fbeffffffdfffd5557d14755fc2d257aeafaffdfebc33cf3fafb9fe50dbf7fff5555115400557f0ffbda6f9ddd7ffffdeffff76bffff77fffffff77ffffffbdffffe492bfffaaaeabffffd75cfffff2495fffd55755ffffe0007fff0
  | 2, 11 => 0xfdb54923fffd5ff550ffffffc7b6900000aaa00000007eb80003ed03007a807e1aa802a80200f21ff58dbf7fffddffbb5fef7ffff1c73db06666913232530c4c9427bc7937ecceb7f7667f597995ebfffffffffffffbbbbfaebeeff5ffff248aaa8abffffffffaa80f
  | 2, 12 => 0xb40a03ee01f82aa00fa00003c85a0781f700fc3d5007d00601e41b6d400055515400003fff0001f2495fffd55755ffffebae7ffffe38c24f99996eccccadf7b32bf800000000000000000000000002492bfffaaaeabffffc000fffe0492bc713c3cefe1e19e79f865c
  | 2, 13 => 0x55550514154067fffdb7eeeebffd7d7f9e7b15f3fdabffffffeaaaaabe800aafe038e7b60cccd226666a69a99a852495e389e1e77f0f0cf3cfc32e1202800000a0280000500600003cf3adbf6665bbffffe082ddae1c73a49f3332ff99995975e657a
  | 2, 14 => 0x4bfffe55fe07d55fff5ffffc37ffffffffffffffffffffffffffffeb093e7775baaa22a88288ae1b6d438ec3c3101e1e6186079a3ffffffffffffffffffffffffffa49006190f0c40000006181468db6d400055515444443fff1101fb6d438ec3c3101e1e6000079a0
  | 2, 15 => 0xfffffffffffffaaaafa28eabf8490436fd555d5776650001ddfc000000000000015554000055001ffffffffffffffffffffffffff924afffeaabaafffff0003fff87fffdb7eeeebffffffffffbb5ffffbbfffffffbbffffffdeffffe492bdf33d7cffe1e19e79fd67c
  | 3, 0 => 0x924afffeaabaafffff0003fff81142124cc4c37626646185991e2492bfffaaaeabffffc000fffe097e1f823fc0f0abfe0bfe7f86f4bf5fc11fe07d55ff05ffffc37ffffc922aaa2afffffd146aa0000001b6eaaaea800000000aafe001af2408000aa0044a05180000
  | 3, 1 => 0x924afffeaabaafffff0003fff800000000000002aaa82eb8aa03c000006a802e080000000000f212495fffd55755ffffe1867fff3e38c24f99996eddddadf7b76bfc9257fff555d57ffff8001fffc00001b6eaaaea800000000aafe16dbfe79bc3ceff5f5fe79f865c
  | 3, 2 => 0x53920400011002250084000079e77fffdddf777777e595ddfebbef493e7775ff3332baebccaf5ffffffffffffffffffffffffff6db500015545500000fffc0007c9257fff555d57f7f78001fdfc12fc3f047f81e157fc17fcff0dfffff6dfbbbafffdfdff7dee57e
  | 3, 3 => 0x24b88892a00000000222b8000036dd555d500000000155fc092578e27879dfc3c33cf3f0cb80000db755575400000000557f0004292040000000225000000000029c9020000880112804200003fffffffffffffffffffffffffedbef240aaa8aa0044bfff8000f
  | 3, 4 => 0xb40f02ec01d07aa00fa00c028875de127ceecbf666656ffd995fc000000000000000000000000016dbf6dfb93afffffffe79eed7cfffffffffffffaaaafa28eabf877fedb7ceeebffefff7fffbb5fffffe491555157ffffffff5501e4dabff33d7cffe1f59e79fd67c
  | 3, 5 => 0xffffdb67fffd5fffffffffffc7edd436fdff5f57feed2fb9ffffc014e48100004555dd577d5501fefbf6dfbb3affffffff7deed7ef3ceffffbbbeefffffcb2bfffd7fffffffffffffffffd147fffc12fc3f4cffafe157fc17fcfffde00009204445000000000011280
  | 3, 6 => 0x2495e389e1e77f5f5cffffd72f804a80000002a80000014600003fffffffffffffffffffffffffe0000db755575400000000557f06db500015545500000fffc0007ffd636fdffff77feed7fbdfffffbef493e7775ff3332bfffccaffb7f56dfbb92f5ffffebfe6ed7f
  | 3, 7 => 0xe38c24f99996eddddadf7b76bfffffffffffffffffffffffffffd2c81b047f80a15774175cff0de492bc713c3cefe3e39efbf8e5dffffffffffffffffffffffffffffffeda3bbb6affffffffeeea3c71cf6c1999a44cccd4d353350a00009204445000000000011280
  | 3, 8 => 0xff286dfbfffaaeeccaa003bbf87e9036ddfffd57faa87eb9ffffc92578e27879de82833cf3a0cb9241049f111255ffbb40006ed70fffff3cdf5e77aaaafa28e83287fffc922aaa2affffffffeaa03f64a80198506002800c30c00306492bc713c3cefe1e19e79f865c
  | 3, 9 => 0xfd204923fff80ff550fd73ffc79042125cc4cb7606046185915e3fffe491555157ffffffff5501ffffffdfbffaffffffffffffd7ff38c6dfbbbbeeffdda820bfff87fffff7effebffffffffffff5fff481248fffe03fd543f5cfff1e0000000000000aaaa0bae2a80f
  | 3, 10 => 0xffff924555455ffffffffd5407f1c6127ccccb7666656595995ebfffe491555157ffffffff5501e18629204ccd220000069a91285f3ce924511044fffffcb2954050a29c9830034891112904200a038e3093e6665bb3736b3cecdaf7fffffcabfe8fbffffffffff86f
  | 3, 11 => 0xfd204923fff80ff550fd73ffc78e39ed83333489999a9a6a66a14014f6c1888a440089402122501fac5b64ffff01feeebfae7ff8febfc904155054ddffadff95407c104127c44495666650001995c00001240888a00000000002250000009204445000000000011280
  | 3, 12 => 0xffffdb47776d5ffffffffddd47edb50a3a0e0840787986181a48fffffffffffffeaaabe8a3aafe1ffff6dfbbbafffffffd75eed7a2495e389e1e77f0f0cf3cfc32e7fffc922aaa2affffffffeaa03e492bfffaaaeabffffc000fffe097e1f823fc0f0abfe0bfe7f86f
  | 3, 13 => 0xe38c24f99996eccccacb2b32bd0c396d83331481999a8a6866a1431c76c0199844c4cd0d353340bb6d438ec3c3101e1e6186079a3ffffdb67fffd5fffffffffffc7816fdb6e0003f805578146001c000000000000000000000000001c71849f3332dd1111504144570
  | 3, 14 => 0xffffff77ffffdffffffffffff78000124c00015000000000001c2492b6d9aaae03ffffc000fff01b7f5fffffd7f55555e050557f0f38e24ff999eececcbcb2b32fd36da8000aaa2a800007ffe0003d2fc3f6effafe957fc17fcffffe0000d821540500000000055060
  | 3, 15 => 0xfdb5ebabffff7aaa0ca28eabe8016fdb6e0003f805578146001c3feb1b7effffbbff76a882fffe0db6adb77ffffe00001fffd57ffb68c6dfbebfeeffddaf34bfffe36da8000aaa2a800007ffe0003c00000000000000000175c0001fc71849f3332dd999959656657a
  | 4, 0 => 0x4ba06c11fe06855dd05f73fc37b6da8000aaa2a8000079e600033840092e6664ab31103248ccaf597f169f3b92f5bbff4bfe6ed7ffffffffffffffaaaafa28eabf87fffffffffffffffffffffffffe492bfffaaaeabffffc000fffe0db6a0002aa8aa00001fff8000f
  | 4, 1 => 0xffffffffffffffffffffffffff800036dd555d500000000155fc000000000000015554175c5501fd7f9f9f3ff2fdbbff5bff7fd7ffffffffffffffaaaafaebeabf9f9c636fddddf755445410555fc20821b3e2aa4ab77768000ffae1c71849f3332dd1111504144570
  | 4, 2 => 0xfd206dbbfffaaff550fd73ffff80002491555c000000000155e020922d3e2224ab77fe8000ddae1d7f969f3bb2fdbbff5bff6ed7f820824f88892acccca000332b87fffc922aaa2affffffffeaa03fffff6d9ffff57fffffffffff1fffffffffffffffffffffffffff
  | 4, 3 => 0x2dfb6dc0007f00aaf028c00387ffffffffffffd5557d14755fc3fffe491555157ffffffff5501fd75849f33b2dd999959e76657b2495ebabebff7f0f0cf3cfebee00000000000000000000000000071cf6c1999a44cccd48213350038c5b60cccd006666a68a19a85
  | 4, 4 => 0x1111014504402fffffffffffffffffffffffffffffffdff7f7dfffffffffffdeffcf3bcff3f3efff9f9df7dfe77efff5ffbbfffffffffcffffffff816fc9220002a8055781460000124800000500000000030c00006492bdf77d7fffe1e19e79fd7fc
  | 4, 5 => 0xffffffffffffffffffebaffffd7ffffffffffffff7f7fdf7fdffadb7fffffaffffebebfcf3faff9b6d5fffffd755ffffebae7fffffffff3cdf5e77fafaff3cfc32e71c636fddddf7666656595ddfead03c091005016a803e80300001ffffffffffffff5f5fe79fd7fc
  | 4, 6 => 0xeffdfff9fff7ffdffeffffffbffffffffffffffffffffffffffffffffefbffffdffffffffffffbe05bf6db8000fe0155e05180070ff6afffffffaaffffffd73ffffffdef7fdffffffffef7fffffffffff3f7efffffbfffebffeffffe000018641431000000000051a0
  | 4, 7 => 0xffffffffffffffffffffffffffb7faf9c4faf3bfaffe7fffeb97e40280198006002800c0000030000000000000000a0a0186028036db5e389f5e77f0f0cffffc32fffffffffffffffffffffffffffffffffffffffffffffffffffffe2806060c00d024400a40080280
  | 4, 8 => 0x8248fcf8aa92addffa0003feb87fffc922aaa2afd7d7f9e6a003240280fb802e0aa803c00000f20049428a8000100014600000020ffffffffffffffffffffffffffda0781f700fc3d5007d00601e40092adb70000a802abc000000e1b7f5fffffd7f5ffffebfe7ffff
  | 4, 9 => 0xffffda45ff455ffffffffffc078618800022208800001a6a00015bfd6480555157d7ff3fff5501fb7f5248aa80a1ffffebfe2a80ffbfeffffffbfefffffdffbfffffffffffffffffffffff9e7ffff3fffffffffffffffffffffffffffb6b0402aa8abffeb9fffaa80f
  | 4, 10 => 0xfffaffffffffaffffffff3ffffb7faffccfff3ff87d679e7f59f3fffff957fd1f7ffffffffff0dffffffffffffffffffffffffffffffffffffffffffffffffffffffedaf5d5ffffbfd78679e7f5f73aff3f3e7fe5fa22aaa0a2aaae1fed5fffffff55fffff4007fff0
  | 4, 11 => 0x924afe54aa028fffff0003fc307fffffffffffffffffffffffffffdaa491555003ffffff5c5501ffffffffffffffffffffffffffff7dffffffbfffffffffbefffff7fffffffffffffffffffffffffffdab6d9fffe03ffffff5cfff1fd7f9f9f3ff2fd99dd59757757a
  | 4, 12 => 0xdbfafffffebfafffff0283fff87fffffffffffffffffffffffffffffff957fd1f7ffffffffff0dfffffffffffffffffffffffffffe3ccfcf9bb96eddffacb2bfebd6dfd7f2aff03c7ffffaff9fe1bff6d78e27d79dfffd73ffff5cbfffffffbbffcffffffffffffe7f
  | 4, 13 => 0x1ffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 617 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 617 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 617 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 617 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 79
  | 7 => 709
  | 8 => 539
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x13fe2e11
  | 6, 0 => 0xdb3f6172d880360ad51aa9a9ced8ace8cbc10616c9e41071c9cbe0cdc9736947c7929ddcc6cf1617c5f003deb9d4a060b9470a4aae462bd6ad29d428a55d82cca3262b90901bb64b8e7910317fc64efb7c572b4979fe80ce764964a875d186f77115d7c46dda64926ce8dded6bcf3a5d6aefc79d6a0c9de564cbbf5563984df35bd40b435aafa4e957a7116c564b8a37548a85c5515b03544f73c16c4e4bff764a1f059f497a1cd349014357456dd86840189a4d3ef9b2db38c4993d3567b73232b5acb22f0c67022ad6cdcc1ea0af631d7eed981d4ec1ff1a5dbf6415b8065915501372153271cb14b3c929119cf561110577f41063eb9200d37641007639d8
  | 6, 1 => 0xfecc3ef0fc5b28e0fb9606b0fab5154af8dae737f3451f34f19ffd76ee5ab2cbea94f0caea5c762ae82eb065e518bc90e4b16a3ae4353454dc10e298
  | 7, 0 => 0x165ad6cc1557faf41424fd27134569fd12f79db51297dbf81288ee5b12694c9c124f981e124acf1412373fbc12344f221014415a0ffd77280fbd7eb90fa26a3a0f3ad1d20dcbec5d0d69f8b30d2eb4f20c5e15e80c56ccd00c51f0e90c3670f10b57c2f90ae507220ac65b250a9c659f0a6e173a0a4627ff0975d7d20944c5ab09380fd4085d631f08574190084304f0083d211707f001d1074f5184072f7f9a06e1b5240562d82e04c274a204bc7839048b09aa0488472a045ad59204149159039d8bc8030285c302f837d302df34f902dd727602d6b5970285c8da025be685020ad8a401dfd2d501c0a2e700fe0bba00ddacaa00957acb005c1ca100162e73
  | 7, 1 => 0x2cd3970b2b9b32122b71bea22b6264c42aff62512ae324b12a9d141729689b0728f77bf628f7221728ab0abf28a985ec283e1289279ef905279bda7726cf67d326bde4b6266796a225fbf88525b09a14254d36b024510b1c23f4142323d66c0123c3d3e623bd7fd623aa150623622185233bb58922ee6797227764612272cfa3220049b521fc0c0b218e6eda21811b9d203fc949202c095d1ff036351f4709081f0ebbb21ec5cdd51e9c7e4d1e4bb9171daf3f791d7eed981cf51ab41cbdf5551cbc460c1cadccc41c0f84c21bcad3701b7925b01ae8699019f6988819563795193520121931313f19011df917bf34b4175808f016fee69616db87d516d9da46
  | 7, 2 => 0x49d14abc498803884982a83a4969bd2048eba98648d1af47487a7262484a46c9470492d1459003fa453a4809449cab7f4405252043c3903843c02be143bbe51b4345d1d14345535f42b5b8a041d1236f4128b85840b38b234062af3140383abf3fea01423fd82b493fd77e7f3f565a033ea6761b3e06d4c33da1925e3d79f0be3d53b7463c1464d73bdd40a63b88248039eef4e7399a680e3981a120393e2975391d2efe391876fc375409f436e9b4de36bea9dc369f1995362166ce34fd8f94347febe233a2557d335a973e330fd5ca3293c93d32607e9c30e893b330cc821c2f45eb3b2f3b37e52f2ce4cc2ebffb4f2e44bd4a2e17c79a2dc2b55f2d3c4e34
  | 7, 3 => 0x610723526101f15c60633bfc5fe8db155fd8f5d75ef28c9d5e5e75555e21f32a5d81b6995d378f395d2738d75c75eba05c4423e25c42c0595c19f3645c09abb45bf685265be9bf4c5bd7019d5bc1c96e5bbbe13e5bb265c85b5bdba75b2597be5a659f515a50481d585f81d5577cac4657070c4f566cd1dc56675b1955d2529655cf12405569db40551bf51d54e7b6d85476faa353fe502253f4d42853ba1c8252ffcd5b52d7e4e85258715f51b27c0b5155b47850ab23cf505c8c794fdc9dd44f794c924f3dc68f4f3155844f29e0d14deb8f024d5727714cbfb1264cafc42b4c87408b4bb054c54ba432784b49022a4b1ddb444ad4bf8d4a50ca2949fab5e9
  | 7, 4 => 0x7609b9cf758df98c751a8a6974a1b22b746f70fc746f14e674229c8073fad5ba731dec59731551ac72bce2ca72b66a12725cb801722a8a6e7168e67071483d0f70a254b3709007b370695d32705096566fea429c6f61bd9c6f32fc426f11c6f56e2fbe2a6def1a866dc9ac696cd6c8606c85ab036c8448876c3955c36bdbbe3f6bc734426b71051d6b141f176af397156a73980169cebe9e68f996fa6889e0736807888b67bbe753679e9220679d2e7c6770f19466cbbb60662ec624660321b8655ad6176522b22b64e7d4c5647e4f7463e0daa363c01e07638eed7c63794d07630d969562ccf2c462c30789629bae856201cc4d61c4ca0961b8fef361109d0b
  | 7, 5 => 0x8b02c9b08afb01f28a6c67b389a81592890870db882df26787e6404786cf900d86c4cffe86a6bff686a4b7d68698f625868e9052867a875885ab29b3857d0f5785325e8684a2a97384677fe9846045eb8422344c83cb0ce182c7909582c4879382bdd06b82af60f182a2963682483f67816145a28159c9f080761e00800163fe7fefb15a7f7740317f34ac6f7f16c98d7ed72b9e7e36f1407e1a41d17e09bf007ddaa5077d96e0037d8f9bac7d58310d7d2cd0197cee6e4c7c35fc257c23b9497b4e07a07b3c6fc47af6e92c7a6f463679a807f879478440782763937814fb1477b1e1af7780c70b7756b3d07752afe977210dc976ffd32076689af47655c9c1
  | 7, 6 => 0xa5131d6fa4a96a1da48c7509a478b6a8a454e127a30438a1a269bdb0a20951b7a144e972a13bc272a11191f4a0aa0458a00a0aa4a00816c69fd08e859f473ef19e937c8b9e57715f9dede79d9dbfc3e49d693aad9d6834e89d1eedb49d16fe069c952b279c6c5b109c542b6c9c115c8e9c03925b9ad50d409a9a9c9d9a71029c9a5a1d3399eba47299e8769b993fbe5398df513a98d5e95c98d1428797e462b797acbdb19752cf4797457b0a96e4dc7b969f2afe963e4554962322f89430861d928f3749913e8f9f9113a2ba8ff1716e8fc7441f8f0d1f5a8eec82708ec5d16a8e112fb38deb1aab8da15e9c8d6196138d31ab898bcf54e98b4205528b313f37
  | 7, 7 => 0xbb173b15bb08f23eba7e6cadba389469b966b376b9042b79b8f1c043b89f86c5b89cf869b88be143b8326cf4b7ae08a2b7a1f54db78e6097b777c4cfb7599c14b7103733b7071ed1b67cc0c3b678c9cab5f12616b5c738d6b5a4d64fb5a174f8b4c678f3b3e83fc9b398956eb374fb76b34acaf8b2e33d5cb2de4f3db252dd0fb1d6f7a8b1c24a7fb17be717b12b8a76b03607c1afbc9eafafb0dd90af95b2a8af52cb6aae42d19aad543729aca9cdc8ac52b293ac013418abb50135ab8d39dcab53afa1aa497874a9cf8fa6a9b9bcbfa9430d46a87b8a63a7d3d57ba7776998a6a46309a696b787a67bea5ba637c91aa628c0c7a616e4bfa5b70c88a5b5c75a
  | 7, 8 => 0xd271b2e9d18d3e2ad10a9143d09f043ed0590796d02833bacfd87c68cfb91ec9cfa4cb5dcebd5b67ce21b05ace143b7dcdf784aecded8847cdd53e1bcdd1fc9ccd679067ccf611f9cbc0b069cb4442ebcb1b72d4cb034330cae3e5e9caaacbaaca82e4d1c9e741a6c994b0ecc952a32ec91f10f5c87414b8c7f433a2c7e57170c7c348a0c7adb006c7699c7ac61e73d1c5ce7ccec57678aac4f17584c45af3f8c43be9b6c412c2bac3b5201bc24e5a2fc1ef4465c1c6a856c1ae50e5c19b879fc1816788c1609695c11c134cc07bc497c03691f8bff9f808bfee87bcbfa77781bebb03bdbdbc371ebdb64b1ebd339cbebc9c0c5fbc96136dbb45ae94bb3418a8
  | 7, 9 => 0xeb57e23beb1a5020eab87239ea86bbdde96eb876e96612c8e825346ae6f9e90ee6e25abfe6d02b6de603d098e55f3bdfe53031e4e4cb9d88e44420c6e4428f14e3d9d697e164da7ce13c0a65e123dac1e11b01c6e10285b9e0c3e70de0860f6ce02ea024e0277a65e01c9ac7dfcc4edcdedfcd84dda7b50cdd924453dd6ea5dadd515f9add33be28dd1950dedc9f5b07dc16dd87dbef145fdb80ec10db640746db57c61adb126aabdb0b6f7cda9b2f8cda208f12d9fd25a8d9b7986dd9541a87d8c49050d8726130d7d4ee3dd6cee20ad69e9c4fd633f60ad6324223d4f9c91cd4e71ac7d4a27a0dd466244cd40fa247d3e96be5d3dcceafd2f411f7d2b6f227
  | 7, 10 => 0xff49b02ffde618fefd3b8b21fd0dbf9cfcef2995fcd4e632fc29c4fafc16a82bfbb3eaeffba17b77fb7b65c8fb70e3a1fb48ea22fb3647f0fb303ff5faf72a31fab5154afaa06856fa0eb0fff9ff19d6f9fde3c6f905cab7f8be94e6f8b10098f8aa079bf88b93dff6bc8ae0f6a6a6fdf6819ca5f5ef83e5f4df953bf4c76597f4a87c20f494a606f47d0dc4f425906ef4216b0bf3cf99bdf35e7998f3412ecff28e22a6f2426102f22a66b7f1ee5b8bf180fe26f0efa983f0eb88a8f0af8180f06e3af4efac982cef505835ef411704eefdf988ee9f484bee587d50ee4b3756ee42a838edc161b4eda1b045ecdf4bdaebe9a055ebbf6fd7eb7388ebeb5b6847
  | 7, 11 => 0xffed5e5cffdf9f6affd52eb8ffa51c9eff5e4a71
  | 8, 0 => 0x1b5837d81b23c1681aea0a4d1a3c9bce194af0fa1795e897165c071915d593211526407d1424fd2713a0aeff13753dcd13741cbf136fccfe12859ef01203cd3d11f56dd811f2fca411984aaf1133706110fb98ac0fc3b1df0f3fa5900f3ad1d20f0eb80d0e6e27760e0815b50dcb36fc0d82bce40c773f860c61d3620c0d30c80bfe0a830a944c7d0a39349c09d68ccf09b19a35091c800908f35af2089092cb084ce4640833f081082f42f207db97c807c4f17b074f5184069910f8068a0226060e483705dedabf0542e9eb053879fc04f8aa7204d926380449746d03b7b653025d084f02364b0c02211b0c011ae94c00e490f200e34df100ddf2a300274461
  | 8, 1 => 0x3a93fdb63a5d6d8d3958a0f3392c4c5d38e13390386f3fd6378e462f375cae6737599ab236b8da2f36a4a3bc3674907336650291360eea8235758c3a353ad8eb343d60ba3338a5e1330fd5ca32f7a62631f62cad31cd2cc231caa44b3157935130290db42efa42272eaf12402eada9342e4d59812e1d54c32dc2dfc42dbc729b2d85324f2d4e2c012c76797b2b6edaf12a709c152a2e847a29c14690298a64c92946da27281f543527b71d7425b09a14254a64ef24ebbc022406283b23d66c0123c8f7f123ba19b02337f35b22e9472922a83ace227957f72272cfa3209f67771f233dd11e4a28f41dedaf2f1d29cf891cca14431c726da01c4f9d401c21cf93
  | 8, 2 => 0x56d70d6f5628883b55ca6f1f5531749d54e7127f54acda40548865cf547a381d53f2a6e153a138d552d9dbb35288adbf5169f3c25146eedb4f47666b4ddd2f934d654bd94d625a1e4d1f0d0a4d0926484b8bd0864b1a6c944afeb5044988038848f21333487a726248729a8747b97a1f475dbbe84732c7a14719203d4674aa7a46710d20462e36a145f21165455186bb44fac76444bce07c4328eb0143007ac4426ce2424223348341a5e6104127055140fbaa51404f1c0b404bf1993ff68f7c3f6bf1183f2081f13ef803273e95daab3dd5d1c13d79f0be3d64d1663d5b38783d4653de3d421e443cecc7523c82caf53c5a87423c1a0eb13b7a38d33b26574a
  | 8, 3 => 0x7506df3b744b2fc673f5bfea71e3484c71d9b716716e180b70c409cc709f29e06ffb47d66ff842d26fe334a96fdeeb236dbc6b376db13d6a6ce1db266aa615616992b6f7696c7d4d687be4eb686b79bd6820446d67fd978d670c27f96673a3f3661c891c65b7cff065a9e554658d4dec6589e6d0657e3cb1653f837665141a55650d018564fe0ced64ea79b1640b0b2163e0daa3632cf89862fdb38362e4a82462df2e2261ef8f4561ba2ea661acaf40615fcb71615cecf9611f4c9560e2837260b4fdac60800df65f0070025dfdfb1f5d9313835c4f4d0e5c19f3645b642e405ab1743c5a718fc258d9d417586cdc5d5843cc1457897d1857071c3856f6dacc
  | 8, 4 => 0x9510fdda9501a0859422854893ed392e93bc194992e0a5cc92b76c1d9222e7709193bfe890bdf7528e8a72468e6174548dbb17a38d6196138cac0e998c564a1f8a80765f87d44ae6878bfb77873e452386ca8c4985e9baae85618e7785096e75847d64f5847427a684515c6283a7510f838f117382bdd06b8245fc6c81a96b4a8166b8128162dfe3813494a080f867438065600a800163fe7fe33ba27fd0a08c7f3218677eb1fcf27e1a41d17e1902957df89e587ddf8e827d7af2fe7cd1c3137c5139427c35fc257b9511f57b34b1e67b0689127a7d51517a73dcc5789c2ad6775fe21d76f5200b76ce8273769239d87610422375835276757c98e975799391
  | 8, 5 => 0xb8d96746b89f86c5b893fc46b873dd03b6ad522db64c94f2b5f3d32ab4bc9425b398956eb359fd8cb2f317fab288bb04b1c03c6dafb0ccd5aec60e88ae42d19aadeac070ade1302badb40031ad2b887facd12ef0ac905a35ac03c689ab8343f3ab80dad7aa179779a9dcb0daa87d0737a854886da8249728a7d6ccb2a7b45779a787170ba637c91aa4219285a31aba40a250b03aa1f93924a11191f4a02f27be9f9d36f59f665d639f1e214a9ea809f79e937c8b9e7fde839e6b37349e2ebeaa9d99e6009c2db8489af4a6149a6fb1559a2e810c99e605dd9980045f988a940b975a855b96d0746a96c7ac3d9676bde995f6170295dafd7595a5e4029575775e
  | 8, 6 => 0xd3360f72d2ef6187d2cc32a8d292fa8ed20732cdd12c9509d0a04b2ccfa4eee7cf2bfc21ce88a557cdf784aecd12eb77cd087d4bccf7257bccf611f9ccb1442eccaea0ebcc48fdc4cbf8a2e1cbc2a3a1cb4cccc0caff024acaea6e3dcacc134fc88e04d1c7b2b977c6ff1725c6961c3bc665ab70c5d12534c5b466f5c56e85b2c541960cc4fea445c401c7bcc3fbbc62c3c94e1ec28895cfc2838668c1c961a3c1a17268c13ca045c11ea7c2bffa6377bf932072bf604b5fbf203be4bf043721beaa9bedbe46a967be137c31bd29a123bcb2b5c1bc493651bc1bf5eebbec2fc5bbe65413bb73ec4ebb3c7291baf6b536bac7e909ba6412eab91526ddb8fca74c
  | 8, 7 => 0xf2becd6af284aa95f2721ab8f1c13b9ff110d2ecf0cb414af0ca0198f0787967efced22eefa22a00ee9ef714ed4cb68ced407379ecdca221ebbf6fd7ea52f08fe9b49d18e98d012ee90c618ae79942e3e7919837e7484ecae682d354e5b9d19ce5b3348ae4f1973be48b24f7e42de242e39c45fae2b31bb3e2a438f4e2699555e1daa23be1b418c1e18cd7c5e11b01c6e052c65fe02ff8c6dfdc66f4df752a01ddcd7784ddcd5c28dd4e61d9dcae7700db22e5a3da3e4308da3bba91d9ce1a0cd8a178c2d8a058a1d85ec19bd7a55292d72c1efbd7202886d70629ebd6d9413cd5a17579d58cc4afd5785759d56e1b5dd5615f69d544fd3ed4faffb6d3770f2d
  | 8, 8 => 0xff4ee851ff42f187ff1600c5fdcbb131fdae81a5fbfa4a8afbb07c3ffb7f6cb6fb443382fad91c3efa8ae9a3fa551912fa15893bf98822def98187cef9305a69f7022c30f6ba45b7f6b1a46cf65a6128f50052a3f4d53b27f3f7ad9df3e99500f3b5d1abf3481209f2d2750b
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faaa179779a31aba409222e7707b9511f5586cdc5d3f2081f1343d60ba15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6a0808000000000800000000020000000003000006a08000000048400006a02440000354d4200002806a100000d4018800006a18040000048d4200000306a100000d4028800006a00440000008d42000000c6a100000d405080400601a840000600d42000002c6a1000010135080000869a84000061101200000146a10000040350800000d1a840000204d4200001a8a010000014350804006a028401c4404d4300
  | 1 => 0xc1101002286a100001943048040000080200000000210000000820808018420480000001202080000100101000000a08080000050400000000c200000010110000000a008000000210404000001c200000001610000000050808000003840400000242020000002101000000b08080000028400000000000a0000006101000000000200000204400000000000000000c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1d010e30538710d2902883ce34c2812ca241207185103081
  | 6, 1 => 0x20e51628e38e5133c139524d3cd5024d23841ce10d14f391
  | 6, 2 => 0x1014851865828850e117293
  | 7, 0 => 0xa5ea056e77667a571d92172386279d85c8607dd79d75c6da
  | 7, 1 => 0xb5a6e175e6ce798b5d8ac6df76595d05b96b8e18639ea95b
  | 7, 2 => 0x767add95dc9e72e763a1bb1bc638de6de7b092572f8ee961
  | 7, 3 => 0x7a1ca77a1ae5a4e96d75b6dda1bca191e96175d79d731b5d
  | 7, 4 => 0x77179b39d6de7dd9dd29f8dea9c95dce16a1721a08963761
  | 7, 5 => 0x95d9259e787091c75d79e85d95cd636b29f48de6eb7a1a5d
  | 7, 6 => 0x8df9db79c7659617a141fc1e86a8e17a3aad89e6de72bc36
  | 7, 7 => 0x8e5cdc96375c95c761c9b771b9e86c737ae179f7a88f36f0
  | 7, 8 => 0x969c3885e8dd8c796586a79f963e2577113775d79e7ad964
  | 7, 9 => 0xade89b7a36e59696f272885c39ee2585e6df72995d7727a5
  | 7, 10 => 0x96486176577979e95c8a186a99d8f37a695c6df6dd8a591f
  | 7, 11 => 0x95d75d95d9267abc1eadde29a9b79d75fa1c86889c7a669d
  | 7, 12 => 0xbaa76397382276b9709656e4965b2bcec7637a5a9d8e775e
  | 7, 13 => 0x94e95b95f725cf87778657de76599e75caf0b279e6369a5c
  | 7, 14 => 0xb1ce2591cae0721e8ea618de78e79e85b85db9c8dd75e9e5
  | 7, 15 => 0x81c7e18dd79da5d97899e79d71cbaaaa17a079c86275ca7b
  | 7, 16 => 0x6dc6da6e7c2b71d89e71cc1b75c86875e8db95b75ca4f71c
  | 7, 17 => 0x7db8ea831863969c6675c7a3b1d75b7df91f762ce58e16dc
  | 7, 18 => 0x6db8dc7ad91d79d6de9db7e379cddedf1c1d7a97dd86d753
  | 7, 19 => 0xddb86a6df95b75d71e7a42f3b2daaa85475b69eb1d96c6dc
  | 7, 20 => 0xada71f71db9c6a5adc6ddc6b970a4e95e7a879c85c81d8dd
  | 7, 21 => 0x8dd8dd75d81b96196575ddde6da7257656ea72186d963cf3
  | 7, 22 => 0x299e975d
  | 8, 0 => 0x6a1e258f076186186575daab76579d86186576185a75d91c
  | 8, 1 => 0x9657737a195d85b7ddb3c7a585c96179d85da9c961967761
  | 8, 2 => 0x865c9ea5fa9d95d861a5d9217a185e9657667b095c7629f0
  | 8, 3 => 0x92579ce1d85dcb875db1d75d86175d81d79e96195d75e85d
  | 8, 4 => 0x85c76595d8658db86196a86572176575dce585e85e75e95f
  | 8, 5 => 0xc1e75c81e76bcdd7b196a99d79e9a59227dd8a1a61961c61
  | 8, 6 => 0xb1dce176876c75ec1d79ca9d75da5e75d76479d79db5e865
  | 8, 7 => 0x7a185c7f876172995d76379d96b765765add7a57a871e75b
  | 8, 8 => 0x8217ad75d8699e175e75d867e2176d76196c79a7a171d971
  | 8, 9 => 0x75d9616e199d6e889d85d79d7268617617a575d76282179e
  | 8, 10 => 0x95dc5dcb175e86586175c95db2171e85a7656dd71d7a285e
  | 8, 11 => 0x85d76571d95d85e76176376171f71d965ade7e1b6c9e876d
  | 8, 12 => 0xca1a9d961767a9e86586176576475cba581e91e95c79c79c
  | 8, 13 => 0x75d85d761973ade76185d77095b85da1d95d6a181d6a5761
  | 8, 14 => 0xa1e761a5e79d85d8719a471d75c8736e575d85d95adf3761
  | 8, 15 => 0x85d77276585f97072d85d75d79e79dc7886b72771d7a976d
  | 8, 16 => 0x217a58667219dd8617a186279b7ab7a175dc9d868
  | 9, 0 => 0x2186176175d75d86175d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 3 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 5 => checkCutEntry dom_123 roots_123 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 272 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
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
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1637 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 1632 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1637 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)))) (range_split (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800)))))) (range_split (range_split (range_split (range_split (range_split z7_816 (range_split z7_832 z7_848)) (range_split z7_864 (range_split z7_880 z7_896))) (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008)))) (range_split (range_split (range_split z7_1024 (range_split z7_1040 z7_1056)) (range_split z7_1072 (range_split z7_1088 z7_1104))) (range_split (range_split z7_1120 (range_split z7_1136 z7_1152)) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216))))) (range_split (range_split (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split z7_1280 (range_split z7_1296 z7_1312))) (range_split (range_split z7_1328 (range_split z7_1344 z7_1360)) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424)))) (range_split (range_split (range_split z7_1440 (range_split z7_1456 z7_1472)) (range_split z7_1488 (range_split z7_1504 z7_1520))) (range_split (range_split z7_1536 (range_split z7_1552 z7_1568)) (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632)))))))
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
private theorem z8_864 : ∀ i, 864 ≤ i → i < 869 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 864 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 869 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 z8_528))) (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)))) (range_split (range_split (range_split z8_656 (range_split z8_672 z8_688)) (range_split (range_split z8_704 z8_720) (range_split z8_736 z8_752))) (range_split (range_split z8_768 (range_split z8_784 z8_800)) (range_split (range_split z8_816 z8_832) (range_split z8_848 z8_864))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 50 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 50 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282302032966978826050117403792113664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109593__k11_aux

theorem PEqualNP.Outside.V_meta_109593__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302032966978826050117403792113664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302032966978826050117403792113664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109593__k11_aux.upper, PEqualNP.Outside.V_meta_109593__k11_aux.lower⟩
