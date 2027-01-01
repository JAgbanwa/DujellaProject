import D18.Search
import D18.Squares

/-!
# Certified witnesses at the exceptional values of the fixed table

Each leaf records (n,a,b,r,h) in real and √(-2) coordinates. The two
regular triples determine c and d. The check at each leaf proves the
two remaining square equations and all distinctness and nonzero tests.
The lookup only selects an already certified parameter. Its result is
compared with the input so that no completeness assumption is needed.
-/

namespace D18

private structure Entry where
  n : R
  sound : ∃ a b c d, Quad n a b c d

private def verified (n a b r h : R)
    (ok : r*r = a*b+n ∧ h*h = a*(a+4*b+4*r)+n ∧ Valid a b (a+b+2*r) (a+4*b+4*r) := by
      unfold Valid
      decide +kernel) : Entry := by
  refine ⟨n, ?_⟩
  obtain ⟨hr, hh, hv⟩ := ok
  refine ⟨a, b, a+b+2*r, a+4*b+4*r, hv, ⟨r, hr⟩, ⟨a+r, ?_⟩,
    ⟨h, hh⟩, ⟨b+r, ?_⟩, ⟨2*b+r, ?_⟩, ⟨a+2*b+3*r, ?_⟩⟩
  all_goals linear_combination hr

-- The witnesses come from the 11 × 9 table and the seven supplemental
-- choices with their conjugates. Branch first on the imaginary coordinate,
-- then on the real coordinate to keep kernel evaluation logarithmic.

private def neg24 (u : ℤ) : Entry :=
  if u < 12 then
    verified ⟨-18,-24⟩ ⟨4,0⟩ ⟨80,-64⟩ ⟨-20,7⟩ ⟨36,-13⟩
  else
    if u < 36 then
      verified ⟨12,-24⟩ ⟨2,0⟩ ⟨-79,-24⟩ ⟨4,-9⟩ ⟨-8,18⟩
    else
      verified ⟨36,-24⟩ ⟨0,2⟩ ⟨-128,10⟩ ⟨14,-10⟩ ⟨-26,18⟩

private def neg20 (_u : ℤ) : Entry :=
  verified ⟨-4,-20⟩ ⟨-2,1⟩ ⟨48,14⟩ ⟨0,-8⟩ ⟨4,15⟩

private def neg16 (u : ℤ) : Entry :=
  if u < -8 then
    verified ⟨-20,-16⟩ ⟨2,0⟩ ⟨6,56⟩ ⟨-8,-6⟩ ⟨16,12⟩
  else
    if u < 4 then
      verified ⟨-8,-16⟩ ⟨1,0⟩ ⟨-55,52⟩ ⟨-3,-6⟩ ⟨7,12⟩
    else
      verified ⟨4,-16⟩ ⟨4,0⟩ ⟨-19,4⟩ ⟨0,-6⟩ ⟨-2,12⟩

private def neg12 (u : ℤ) : Entry :=
  if u < 12 then
    if u < -6 then
      if u < -18 then
        verified ⟨-30,-12⟩ ⟨4,0⟩ ⟨-16,10⟩ ⟨2,7⟩ ⟨-10,-13⟩
      else
        if u < -12 then
          verified ⟨-18,-12⟩ ⟨2,0⟩ ⟨10,-64⟩ ⟨-10,7⟩ ⟨18,-13⟩
        else
          verified ⟨-12,-12⟩ ⟨0,1⟩ ⟨52,11⟩ ⟨-4,-5⟩ ⟨10,9⟩
    else
      if u < 0 then
        verified ⟨-6,-12⟩ ⟨0,2⟩ ⟨18,-1⟩ ⟨-4,-3⟩ ⟨10,5⟩
      else
        if u < 6 then
          verified ⟨0,-12⟩ ⟨1,0⟩ ⟨7,18⟩ ⟨-3,-1⟩ ⟨7,4⟩
        else
          verified ⟨6,-12⟩ ⟨2,0⟩ ⟨43,26⟩ ⟨-10,-2⟩ ⟨18,5⟩
  else
    if u < 36 then
      if u < 18 then
        verified ⟨12,-12⟩ ⟨-2,1⟩ ⟨14,1⟩ ⟨0,-3⟩ ⟨4,7⟩
      else
        if u < 24 then
          verified ⟨18,-12⟩ ⟨4,0⟩ ⟨-17,3⟩ ⟨0,-5⟩ ⟨-2,11⟩
        else
          verified ⟨24,-12⟩ ⟨1,0⟩ ⟨-56,12⟩ ⟨0,-4⟩ ⟨1,10⟩
    else
      if u < 48 then
        verified ⟨36,-12⟩ ⟨0,1⟩ ⟨-128,-55⟩ ⟨14,-5⟩ ⟨-26,9⟩
      else
        if u < 60 then
          verified ⟨48,-12⟩ ⟨1,0⟩ ⟨-137,-30⟩ ⟨3,-7⟩ ⟨-5,16⟩
        else
          verified ⟨60,-12⟩ ⟨-2,1⟩ ⟨30,63⟩ ⟨6,-9⟩ ⟨-8,19⟩

private def neg10 (u : ℤ) : Entry :=
  if u < 7 then
    verified ⟨2,-10⟩ ⟨1,-1⟩ ⟨14,24⟩ ⟨-8,0⟩ ⟨15,2⟩
  else
    verified ⟨7,-10⟩ ⟨0,2⟩ ⟨20,12⟩ ⟨-3,-5⟩ ⟨7,9⟩

private def neg8 (u : ℤ) : Entry :=
  if u < -1 then
    if u < -16 then
      if u < -18 then
        verified ⟨-20,-8⟩ ⟨2,0⟩ ⟨33,28⟩ ⟨-8,-3⟩ ⟨16,6⟩
      else
        verified ⟨-18,-8⟩ ⟨4,0⟩ ⟨-4,-26⟩ ⟨-8,7⟩ ⟨12,-13⟩
    else
      if u < -8 then
        verified ⟨-16,-8⟩ ⟨1,0⟩ ⟨34,44⟩ ⟨-6,-3⟩ ⟨13,6⟩
      else
        if u < -2 then
          verified ⟨-8,-8⟩ ⟨1,0⟩ ⟨-1,26⟩ ⟨-3,-3⟩ ⟨7,6⟩
        else
          verified ⟨-2,-8⟩ ⟨0,1⟩ ⟨16,1⟩ ⟨-2,-2⟩ ⟨6,4⟩
  else
    if u < 8 then
      if u < 0 then
        verified ⟨-1,-8⟩ ⟨1,0⟩ ⟨-70,20⟩ ⟨-1,-6⟩ ⟨2,12⟩
      else
        if u < 4 then
          verified ⟨0,-8⟩ ⟨1,0⟩ ⟨-18,8⟩ ⟨0,-3⟩ ⟨1,6⟩
        else
          verified ⟨4,-8⟩ ⟨2,0⟩ ⟨-1,6⟩ ⟨-2,-1⟩ ⟨4,4⟩
    else
      if u < 10 then
        verified ⟨8,-8⟩ ⟨1,0⟩ ⟨-17,-10⟩ ⟨3,-3⟩ ⟨-5,6⟩
      else
        if u < 36 then
          verified ⟨10,-8⟩ ⟨0,1⟩ ⟨56,3⟩ ⟨-6,-4⟩ ⟨12,8⟩
        else
          verified ⟨36,-8⟩ ⟨0,2⟩ ⟨-52,-32⟩ ⟨14,-4⟩ ⟨-26,6⟩

private def neg6 (u : ℤ) : Entry :=
  if u < -6 then
    if u < -18 then
      verified ⟨-30,-6⟩ ⟨1,1⟩ ⟨39,17⟩ ⟨5,5⟩ ⟨-13,-10⟩
    else
      if u < -9 then
        verified ⟨-18,-6⟩ ⟨1,0⟩ ⟨-55,-64⟩ ⟨-5,7⟩ ⟨9,-13⟩
      else
        verified ⟨-9,-6⟩ ⟨0,-4⟩ ⟨0,-1⟩ ⟨-1,3⟩ ⟨5,1⟩
  else
    if u < 3 then
      if u < -3 then
        verified ⟨-6,-6⟩ ⟨1,-1⟩ ⟨1,7⟩ ⟨-3,0⟩ ⟨7,2⟩
      else
        verified ⟨-3,-6⟩ ⟨1,1⟩ ⟨15,-1⟩ ⟨-4,-1⟩ ⟨8,2⟩
    else
      if u < 6 then
        verified ⟨3,-6⟩ ⟨2,0⟩ ⟨-1,9⟩ ⟨-3,-2⟩ ⟨5,5⟩
      else
        verified ⟨6,-6⟩ ⟨1,0⟩ ⟨11,26⟩ ⟨-5,-2⟩ ⟨9,5⟩

private def neg4 (u : ℤ) : Entry :=
  if u < 1 then
    if u < -6 then
      if u < -14 then
        if u < -20 then
          verified ⟨-22,-4⟩ ⟨2,1⟩ ⟨-50,-5⟩ ⟨-4,8⟩ ⟨6,-16⟩
        else
          if u < -18 then
            verified ⟨-20,-4⟩ ⟨2,1⟩ ⟨10,-1⟩ ⟨-2,-1⟩ ⟨8,1⟩
          else
            verified ⟨-18,-4⟩ ⟨2,0⟩ ⟨-32,-26⟩ ⟨-4,7⟩ ⟨6,-13⟩
      else
        if u < -10 then
          verified ⟨-14,-4⟩ ⟨4,0⟩ ⟨-1,1⟩ ⟨0,3⟩ ⟨-6,-5⟩
        else
          if u < -8 then
            verified ⟨-10,-4⟩ ⟨2,0⟩ ⟨-3,-14⟩ ⟨-4,4⟩ ⟨6,-7⟩
          else
            verified ⟨-8,-4⟩ ⟨1,0⟩ ⟨10,0⟩ ⟨-2,1⟩ ⟨5,0⟩
    else
      if u < -2 then
        if u < -5 then
          verified ⟨-6,-4⟩ ⟨0,2⟩ ⟨2,-1⟩ ⟨0,1⟩ ⟨-2,-3⟩
        else
          if u < -4 then
            verified ⟨-5,-4⟩ ⟨1,0⟩ ⟨3,28⟩ ⟨-4,-3⟩ ⟨8,6⟩
          else
            verified ⟨-4,-4⟩ ⟨-2,1⟩ ⟨0,-2⟩ ⟨0,0⟩ ⟨4,1⟩
      else
        if u < -1 then
          verified ⟨-2,-4⟩ ⟨2,-2⟩ ⟨1,-1⟩ ⟨-2,2⟩ ⟨2,1⟩
        else
          if u < 0 then
            verified ⟨-1,-4⟩ ⟨1,0⟩ ⟨-16,10⟩ ⟨-1,-3⟩ ⟨2,6⟩
          else
            verified ⟨0,-4⟩ ⟨1,0⟩ ⟨1,4⟩ ⟨-1,0⟩ ⟨3,2⟩
  else
    if u < 12 then
      if u < 7 then
        if u < 4 then
          verified ⟨1,-4⟩ ⟨1,0⟩ ⟨1,8⟩ ⟨-2,-1⟩ ⟨4,3⟩
        else
          if u < 6 then
            verified ⟨4,-4⟩ ⟨0,1⟩ ⟨4,3⟩ ⟨0,-1⟩ ⟨2,3⟩
          else
            verified ⟨6,-4⟩ ⟨2,0⟩ ⟨1,10⟩ ⟨-4,-2⟩ ⟨6,5⟩
      else
        if u < 8 then
          verified ⟨7,-4⟩ ⟨1,0⟩ ⟨0,-26⟩ ⟨5,-3⟩ ⟨-10,6⟩
        else
          if u < 10 then
            verified ⟨8,-4⟩ ⟨1,0⟩ ⟨-10,4⟩ ⟨0,-1⟩ ⟨1,4⟩
          else
            verified ⟨10,-4⟩ ⟨0,2⟩ ⟨6,-1⟩ ⟨-4,-1⟩ ⟨6,1⟩
    else
      if u < 32 then
        if u < 14 then
          verified ⟨12,-4⟩ ⟨-2,1⟩ ⟨4,4⟩ ⟨2,-2⟩ ⟨0,5⟩
        else
          if u < 28 then
            verified ⟨14,-4⟩ ⟨2,0⟩ ⟨-24,22⟩ ⟨-4,-5⟩ ⟨6,11⟩
          else
            verified ⟨28,-4⟩ ⟨2,1⟩ ⟨0,10⟩ ⟨4,2⟩ ⟨-8,-7⟩
      else
        if u < 40 then
          if u < 36 then
            verified ⟨32,-4⟩ ⟨1,-1⟩ ⟨50,30⟩ ⟨12,-1⟩ ⟨-23,3⟩
          else
            verified ⟨36,-4⟩ ⟨0,1⟩ ⟨-52,-76⟩ ⟨14,-2⟩ ⟨-26,3⟩
        else
          if u < 44 then
            verified ⟨40,-4⟩ ⟨1,0⟩ ⟨-74,-36⟩ ⟨4,-5⟩ ⟨-7,12⟩
          else
            verified ⟨44,-4⟩ ⟨2,1⟩ ⟨48,-54⟩ ⟨16,-2⟩ ⟨-32,3⟩

private def neg2 (u : ℤ) : Entry :=
  if u < -3 then
    if u < -7 then
      if u < -18 then
        verified ⟨-22,-2⟩ ⟨1,1⟩ ⟨-54,24⟩ ⟨-2,8⟩ ⟨3,-16⟩
      else
        if u < -14 then
          verified ⟨-18,-2⟩ ⟨1,0⟩ ⟨-76,-26⟩ ⟨-2,7⟩ ⟨3,-13⟩
        else
          verified ⟨-14,-2⟩ ⟨1,1⟩ ⟨10,0⟩ ⟨2,2⟩ ⟨-7,-4⟩
    else
      if u < -6 then
        verified ⟨-7,-2⟩ ⟨0,1⟩ ⟨22,-12⟩ ⟨-5,-2⟩ ⟨11,3⟩
      else
        if u < -5 then
          verified ⟨-6,-2⟩ ⟨1,-1⟩ ⟨-2,0⟩ ⟨0,2⟩ ⟨-3,-2⟩
        else
          verified ⟨-5,-2⟩ ⟨2,0⟩ ⟨-1,3⟩ ⟨-1,-2⟩ ⟨1,3⟩
  else
    if u < 3 then
      if u < -2 then
        verified ⟨-3,-2⟩ ⟨1,-1⟩ ⟨3,1⟩ ⟨-2,1⟩ ⟨4,0⟩
      else
        if u < 2 then
          verified ⟨-2,-2⟩ ⟨1,0⟩ ⟨3,2⟩ ⟨-1,0⟩ ⟨3,1⟩
        else
          verified ⟨2,-2⟩ ⟨1,-1⟩ ⟨-2,0⟩ ⟨0,0⟩ ⟨1,2⟩
    else
      if u < 7 then
        if u < 5 then
          verified ⟨3,-2⟩ ⟨2,0⟩ ⟨-2,2⟩ ⟨-1,-1⟩ ⟨1,3⟩
        else
          verified ⟨5,-2⟩ ⟨1,1⟩ ⟨-3,5⟩ ⟨0,-2⟩ ⟨0,4⟩
      else
        if u < 10 then
          verified ⟨7,-2⟩ ⟨4,0⟩ ⟨-2,1⟩ ⟨1,1⟩ ⟨-5,-3⟩
        else
          verified ⟨10,-2⟩ ⟨1,1⟩ ⟨-1,5⟩ ⟨-1,-1⟩ ⟨1,4⟩

private def pos0 (u : ℤ) : Entry :=
  if u < 5 then
    if u < -10 then
      if u < -22 then
        if u < -30 then
          verified ⟨-42,0⟩ ⟨0,2⟩ ⟨0,102⟩ ⟨0,15⟩ ⟨0,-31⟩
        else
          if u < -26 then
            verified ⟨-30,0⟩ ⟨0,1⟩ ⟨0,106⟩ ⟨0,11⟩ ⟨0,-22⟩
          else
            verified ⟨-26,0⟩ ⟨0,2⟩ ⟨0,34⟩ ⟨0,9⟩ ⟨0,-19⟩
      else
        if u < -14 then
          verified ⟨-22,0⟩ ⟨0,1⟩ ⟨0,53⟩ ⟨0,8⟩ ⟨0,-16⟩
        else
          if u < -12 then
            verified ⟨-14,0⟩ ⟨0,1⟩ ⟨0,18⟩ ⟨0,5⟩ ⟨0,-10⟩
          else
            verified ⟨-12,0⟩ ⟨2,2⟩ ⟨-1,1⟩ ⟨0,-3⟩ ⟨4,-2⟩
    else
      if u < -6 then
        if u < -9 then
          verified ⟨-10,0⟩ ⟨0,1⟩ ⟨4,-6⟩ ⟨2,1⟩ ⟨-6,-2⟩
        else
          if u < -7 then
            verified ⟨-9,0⟩ ⟨1,0⟩ ⟨58,0⟩ ⟨-7,0⟩ ⟨14,0⟩
          else
            verified ⟨-7,0⟩ ⟨1,0⟩ ⟨3,-8⟩ ⟨-2,2⟩ ⟨4,-3⟩
      else
        if u < 2 then
          if u < -4 then
            verified ⟨-6,0⟩ ⟨-2,2⟩ ⟨-3,1⟩ ⟨2,-2⟩ ⟨4,-1⟩
          else
            verified ⟨-4,0⟩ ⟨0,2⟩ ⟨0,-1⟩ ⟨0,0⟩ ⟨2,0⟩
        else
          if u < 3 then
            verified ⟨2,0⟩ ⟨2,0⟩ ⟨1,0⟩ ⟨-2,0⟩ ⟨0,1⟩
          else
            verified ⟨3,0⟩ ⟨1,0⟩ ⟨-3,0⟩ ⟨0,0⟩ ⟨0,2⟩
  else
    if u < 32 then
      if u < 20 then
        if u < 8 then
          verified ⟨5,0⟩ ⟨1,0⟩ ⟨-6,-2⟩ ⟨1,-1⟩ ⟨-2,3⟩
        else
          if u < 12 then
            verified ⟨8,0⟩ ⟨4,0⟩ ⟨-2,0⟩ ⟨0,0⟩ ⟨0,2⟩
          else
            verified ⟨12,0⟩ ⟨2,2⟩ ⟨-3,1⟩ ⟨2,-1⟩ ⟨0,0⟩
      else
        if u < 24 then
          verified ⟨20,0⟩ ⟨2,0⟩ ⟨-12,-4⟩ ⟨2,-2⟩ ⟨-4,6⟩
        else
          if u < 28 then
            verified ⟨24,0⟩ ⟨1,0⟩ ⟨57,0⟩ ⟨9,0⟩ ⟨-17,0⟩
          else
            verified ⟨28,0⟩ ⟨2,0⟩ ⟨36,0⟩ ⟨10,0⟩ ⟨-20,0⟩
    else
      if u < 48 then
        if u < 40 then
          verified ⟨32,0⟩ ⟨1,0⟩ ⟨112,0⟩ ⟨12,0⟩ ⟨-23,0⟩
        else
          if u < 44 then
            verified ⟨40,0⟩ ⟨1,0⟩ ⟨185,0⟩ ⟨15,0⟩ ⟨-29,0⟩
          else
            verified ⟨44,0⟩ ⟨2,0⟩ ⟨106,0⟩ ⟨16,0⟩ ⟨-32,0⟩
      else
        if u < 60 then
          if u < 52 then
            verified ⟨48,0⟩ ⟨1,0⟩ ⟨276,0⟩ ⟨18,0⟩ ⟨-35,0⟩
          else
            verified ⟨52,0⟩ ⟨4,0⟩ ⟨68,0⟩ ⟨18,0⟩ ⟨-38,0⟩
        else
          if u < 84 then
            verified ⟨60,0⟩ ⟨2,0⟩ ⟨212,0⟩ ⟨22,0⟩ ⟨-44,0⟩
          else
            verified ⟨84,0⟩ ⟨4,0⟩ ⟨204,0⟩ ⟨30,0⟩ ⟨-62,0⟩

private def pos2 (u : ℤ) : Entry :=
  if u < -3 then
    if u < -7 then
      if u < -18 then
        verified ⟨-22,2⟩ ⟨1,-1⟩ ⟨-57,-41⟩ ⟨1,9⟩ ⟨-3,-16⟩
      else
        if u < -14 then
          verified ⟨-18,2⟩ ⟨1,0⟩ ⟨-79,12⟩ ⟨1,7⟩ ⟨-3,-13⟩
        else
          verified ⟨-14,2⟩ ⟨1,-1⟩ ⟨15,-5⟩ ⟨-3,3⟩ ⟨7,-4⟩
    else
      if u < -6 then
        verified ⟨-7,2⟩ ⟨0,1⟩ ⟨-12,-15⟩ ⟨-5,1⟩ ⟨11,-3⟩
      else
        if u < -5 then
          verified ⟨-6,2⟩ ⟨1,1⟩ ⟨1,-3⟩ ⟨1,0⟩ ⟨-5,0⟩
        else
          verified ⟨-5,2⟩ ⟨2,0⟩ ⟨-1,-3⟩ ⟨-1,2⟩ ⟨1,-3⟩
  else
    if u < 3 then
      if u < -2 then
        verified ⟨-3,2⟩ ⟨1,1⟩ ⟨-1,-1⟩ ⟨0,1⟩ ⟨0,-2⟩
      else
        if u < 2 then
          verified ⟨-2,2⟩ ⟨1,0⟩ ⟨2,-2⟩ ⟨0,0⟩ ⟨-3,1⟩
        else
          verified ⟨2,2⟩ ⟨1,1⟩ ⟨-1,1⟩ ⟨-1,-1⟩ ⟨-1,2⟩
    else
      if u < 7 then
        if u < 5 then
          verified ⟨3,2⟩ ⟨2,0⟩ ⟨-1,-1⟩ ⟨1,0⟩ ⟨-3,1⟩
        else
          verified ⟨5,2⟩ ⟨1,1⟩ ⟨-5,-1⟩ ⟨2,-1⟩ ⟨-4,2⟩
      else
        if u < 10 then
          verified ⟨7,2⟩ ⟨4,0⟩ ⟨-2,-1⟩ ⟨1,-1⟩ ⟨-5,3⟩
        else
          verified ⟨10,2⟩ ⟨1,-1⟩ ⟨-2,-4⟩ ⟨0,0⟩ ⟨-1,4⟩

private def pos4 (u : ℤ) : Entry :=
  if u < 1 then
    if u < -6 then
      if u < -14 then
        if u < -20 then
          verified ⟨-22,4⟩ ⟨-2,1⟩ ⟨50,-5⟩ ⟨4,8⟩ ⟨-6,-16⟩
        else
          if u < -18 then
            verified ⟨-20,4⟩ ⟨-2,1⟩ ⟨-8,-2⟩ ⟨0,0⟩ ⟨8,-1⟩
          else
            verified ⟨-18,4⟩ ⟨2,0⟩ ⟨-38,12⟩ ⟨2,7⟩ ⟨-6,-13⟩
      else
        if u < -10 then
          verified ⟨-14,4⟩ ⟨4,0⟩ ⟨3,-7⟩ ⟨-4,3⟩ ⟨6,-5⟩
        else
          if u < -8 then
            verified ⟨-10,4⟩ ⟨2,0⟩ ⟨-9,6⟩ ⟨2,4⟩ ⟨-6,-7⟩
          else
            verified ⟨-8,4⟩ ⟨1,0⟩ ⟨10,0⟩ ⟨-2,-1⟩ ⟨5,0⟩
    else
      if u < -2 then
        if u < -5 then
          verified ⟨-6,4⟩ ⟨0,2⟩ ⟨-4,-2⟩ ⟨2,-1⟩ ⟨-6,1⟩
        else
          if u < -4 then
            verified ⟨-5,4⟩ ⟨1,0⟩ ⟨3,-28⟩ ⟨-4,3⟩ ⟨8,-6⟩
          else
            verified ⟨-4,4⟩ ⟨2,1⟩ ⟨2,-1⟩ ⟨-2,-1⟩ ⟨4,-1⟩
      else
        if u < -1 then
          verified ⟨-2,4⟩ ⟨2,2⟩ ⟨1,1⟩ ⟨-2,-2⟩ ⟨2,-1⟩
        else
          if u < 0 then
            verified ⟨-1,4⟩ ⟨1,0⟩ ⟨-16,-10⟩ ⟨-1,3⟩ ⟨2,-6⟩
          else
            verified ⟨0,4⟩ ⟨1,0⟩ ⟨-1,-2⟩ ⟨1,1⟩ ⟨-1,0⟩
  else
    if u < 12 then
      if u < 7 then
        if u < 4 then
          verified ⟨1,4⟩ ⟨1,0⟩ ⟨1,-8⟩ ⟨-2,1⟩ ⟨4,-3⟩
        else
          if u < 6 then
            verified ⟨4,4⟩ ⟨0,1⟩ ⟨-4,2⟩ ⟨0,0⟩ ⟨2,-3⟩
          else
            verified ⟨6,4⟩ ⟨2,0⟩ ⟨-5,-6⟩ ⟨2,-2⟩ ⟨-6,5⟩
      else
        if u < 8 then
          verified ⟨7,4⟩ ⟨1,0⟩ ⟨0,26⟩ ⟨5,3⟩ ⟨-10,-6⟩
        else
          if u < 10 then
            verified ⟨8,4⟩ ⟨1,0⟩ ⟨-4,-4⟩ ⟨2,0⟩ ⟨-3,2⟩
          else
            verified ⟨10,4⟩ ⟨0,2⟩ ⟨-6,-1⟩ ⟨4,-1⟩ ⟨-6,1⟩
    else
      if u < 32 then
        if u < 14 then
          verified ⟨12,4⟩ ⟨2,1⟩ ⟨-6,-1⟩ ⟨2,-1⟩ ⟨-4,3⟩
        else
          if u < 28 then
            verified ⟨14,4⟩ ⟨2,0⟩ ⟨-30,-12⟩ ⟨2,-5⟩ ⟨-6,11⟩
          else
            verified ⟨28,4⟩ ⟨-2,1⟩ ⟨-10,15⟩ ⟨6,-3⟩ ⟨-8,7⟩
      else
        if u < 40 then
          if u < 36 then
            verified ⟨32,4⟩ ⟨1,1⟩ ⟨50,-30⟩ ⟨12,1⟩ ⟨-23,-3⟩
          else
            verified ⟨36,4⟩ ⟨0,1⟩ ⟨24,-79⟩ ⟨14,1⟩ ⟨-26,-3⟩
        else
          if u < 44 then
            verified ⟨40,4⟩ ⟨1,0⟩ ⟨-36,-52⟩ ⟨6,-4⟩ ⟨-11,10⟩
          else
            verified ⟨44,4⟩ ⟨-2,1⟩ ⟨-82,-57⟩ ⟨18,1⟩ ⟨-32,-3⟩

private def pos6 (u : ℤ) : Entry :=
  if u < -6 then
    if u < -18 then
      verified ⟨-30,6⟩ ⟨1,1⟩ ⟨46,-20⟩ ⟨8,2⟩ ⟨-19,-4⟩
    else
      if u < -9 then
        verified ⟨-18,6⟩ ⟨1,0⟩ ⟨-64,50⟩ ⟨4,7⟩ ⟨-9,-13⟩
      else
        verified ⟨-9,6⟩ ⟨0,4⟩ ⟨0,1⟩ ⟨-1,-3⟩ ⟨5,-1⟩
  else
    if u < 3 then
      if u < -3 then
        verified ⟨-6,6⟩ ⟨1,1⟩ ⟨-4,-6⟩ ⟨2,-1⟩ ⟨-7,2⟩
      else
        verified ⟨-3,6⟩ ⟨1,-1⟩ ⟨15,1⟩ ⟨-4,1⟩ ⟨8,-2⟩
    else
      if u < 6 then
        verified ⟨3,6⟩ ⟨2,0⟩ ⟨-1,-9⟩ ⟨-3,2⟩ ⟨5,-5⟩
      else
        verified ⟨6,6⟩ ⟨1,0⟩ ⟨2,-22⟩ ⟨4,-2⟩ ⟨-9,5⟩

private def pos8 (u : ℤ) : Entry :=
  if u < -1 then
    if u < -16 then
      if u < -18 then
        verified ⟨-20,8⟩ ⟨2,0⟩ ⟨33,-28⟩ ⟨-8,3⟩ ⟨16,-6⟩
      else
        verified ⟨-18,8⟩ ⟨4,0⟩ ⟨-16,12⟩ ⟨4,7⟩ ⟨-12,-13⟩
    else
      if u < -8 then
        verified ⟨-16,8⟩ ⟨1,0⟩ ⟨34,-44⟩ ⟨-6,3⟩ ⟨13,-6⟩
      else
        if u < -2 then
          verified ⟨-8,8⟩ ⟨1,0⟩ ⟨-1,-26⟩ ⟨-3,3⟩ ⟨7,-6⟩
        else
          verified ⟨-2,8⟩ ⟨0,1⟩ ⟨-16,1⟩ ⟨2,-2⟩ ⟨-6,4⟩
  else
    if u < 8 then
      if u < 0 then
        verified ⟨-1,8⟩ ⟨1,0⟩ ⟨-70,-20⟩ ⟨-1,6⟩ ⟨2,-12⟩
      else
        if u < 4 then
          verified ⟨0,8⟩ ⟨1,0⟩ ⟨-18,-8⟩ ⟨0,3⟩ ⟨1,-6⟩
        else
          verified ⟨4,8⟩ ⟨2,0⟩ ⟨-1,-2⟩ ⟨2,1⟩ ⟨-4,0⟩
    else
      if u < 10 then
        verified ⟨8,8⟩ ⟨1,0⟩ ⟨-17,10⟩ ⟨3,3⟩ ⟨-5,-6⟩
      else
        if u < 36 then
          verified ⟨10,8⟩ ⟨0,1⟩ ⟨-56,3⟩ ⟨6,-4⟩ ⟨-12,8⟩
        else
          verified ⟨36,8⟩ ⟨0,2⟩ ⟨24,-38⟩ ⟨14,2⟩ ⟨-26,-6⟩

private def pos10 (u : ℤ) : Entry :=
  if u < 7 then
    verified ⟨2,10⟩ ⟨1,1⟩ ⟨-1,-23⟩ ⟨7,-1⟩ ⟨-15,2⟩
  else
    verified ⟨7,10⟩ ⟨0,2⟩ ⟨-14,4⟩ ⟨-3,3⟩ ⟨7,-9⟩

private def pos12 (u : ℤ) : Entry :=
  if u < 12 then
    if u < -6 then
      if u < -18 then
        verified ⟨-30,12⟩ ⟨4,0⟩ ⟨23,1⟩ ⟨8,1⟩ ⟨-22,-1⟩
      else
        if u < -12 then
          verified ⟨-18,12⟩ ⟨2,0⟩ ⟨-8,50⟩ ⟨8,7⟩ ⟨-18,-13⟩
        else
          verified ⟨-12,12⟩ ⟨0,1⟩ ⟨-44,2⟩ ⟨-4,4⟩ ⟨10,-9⟩
    else
      if u < 0 then
        verified ⟨-6,12⟩ ⟨0,2⟩ ⟨-18,-1⟩ ⟨4,-3⟩ ⟨-10,5⟩
      else
        if u < 6 then
          verified ⟨0,12⟩ ⟨1,0⟩ ⟨7,-18⟩ ⟨-3,1⟩ ⟨7,-4⟩
        else
          verified ⟨6,12⟩ ⟨2,0⟩ ⟨25,-22⟩ ⟨8,-2⟩ ⟨-18,5⟩
  else
    if u < 36 then
      if u < 18 then
        verified ⟨12,12⟩ ⟨2,1⟩ ⟨-12,-4⟩ ⟨-2,2⟩ ⟨4,-7⟩
      else
        if u < 24 then
          verified ⟨18,12⟩ ⟨4,0⟩ ⟨-13,7⟩ ⟨-4,-5⟩ ⟨2,11⟩
        else
          verified ⟨24,12⟩ ⟨1,0⟩ ⟨10,-24⟩ ⟨6,-1⟩ ⟨-11,4⟩
    else
      if u < 48 then
        verified ⟨36,12⟩ ⟨0,1⟩ ⟨100,-64⟩ ⟨14,4⟩ ⟨-26,-9⟩
      else
        if u < 60 then
          verified ⟨48,12⟩ ⟨1,0⟩ ⟨1,-84⟩ ⟨9,-4⟩ ⟨-17,10⟩
        else
          verified ⟨60,12⟩ ⟨-2,1⟩ ⟨-56,50⟩ ⟨12,-6⟩ ⟨-20,13⟩

private def pos16 (u : ℤ) : Entry :=
  if u < -8 then
    verified ⟨-20,16⟩ ⟨2,0⟩ ⟨6,-56⟩ ⟨-8,6⟩ ⟨16,-12⟩
  else
    if u < 4 then
      verified ⟨-8,16⟩ ⟨1,0⟩ ⟨-55,-52⟩ ⟨-3,6⟩ ⟨7,-12⟩
    else
      verified ⟨4,16⟩ ⟨4,0⟩ ⟨-19,-4⟩ ⟨0,6⟩ ⟨-2,-12⟩

private def pos20 (_u : ℤ) : Entry :=
  verified ⟨-4,20⟩ ⟨2,1⟩ ⟨-46,-1⟩ ⟨-2,7⟩ ⟨4,-15⟩

private def pos24 (u : ℤ) : Entry :=
  if u < 12 then
    verified ⟨-18,24⟩ ⟨4,0⟩ ⟨44,50⟩ ⟨16,7⟩ ⟨-36,-13⟩
  else
    if u < 36 then
      verified ⟨12,24⟩ ⟨2,0⟩ ⟨-79,24⟩ ⟨4,9⟩ ⟨-8,-18⟩
    else
      verified ⟨36,24⟩ ⟨0,2⟩ ⟨100,-8⟩ ⟨14,8⟩ ⟨-26,-18⟩

private def lookupEntry (n : R) : Entry :=
  if n.im < 0 then
    if n.im < -10 then
      if n.im < -16 then
        if n.im < -20 then
          neg24 n.re
        else
          neg20 n.re
      else
        if n.im < -12 then
          neg16 n.re
        else
          neg12 n.re
    else
      if n.im < -6 then
        if n.im < -8 then
          neg10 n.re
        else
          neg8 n.re
      else
        if n.im < -4 then
          neg6 n.re
        else
          if n.im < -2 then
            neg4 n.re
          else
            neg2 n.re
  else
    if n.im < 10 then
      if n.im < 4 then
        if n.im < 2 then
          pos0 n.re
        else
          pos2 n.re
      else
        if n.im < 6 then
          pos4 n.re
        else
          if n.im < 8 then
            pos6 n.re
          else
            pos8 n.re
    else
      if n.im < 16 then
        if n.im < 12 then
          pos10 n.re
        else
          pos12 n.re
      else
        if n.im < 20 then
          pos16 n.re
        else
          if n.im < 24 then
            pos20 n.re
          else
            pos24 n.re

/-- A positive test for the precomputed parameters and for all squares. -/
def fallback (n : R) : Bool := decide ((lookupEntry n).n = n) || squareB n

theorem fallback_sound {n : R} (h : fallback n = true) : ∃ a b c d, Quad n a b c d := by
  simp only [fallback, Bool.or_eq_true, decide_eq_true_eq, squareB_iff] at h
  rcases h with he | hs
  · rw [← he]
    exact (lookupEntry n).sound
  · exact square_exists hs

end D18
