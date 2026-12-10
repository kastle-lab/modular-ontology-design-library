# ParticipantRole Pattern
ParticipantRole is a specialization of the AgentRole pattern. AgentRole decouples a role from an actor, i.e. so that a "President" can be split into a Person (actor) and a role (President). The main difference between AgentRole and ParticipantRole is that the module which provides the Role to the Actor is a Thing in AgentRole and a Event in ParticipantRole. ParticipantRole allows a role to be associated with a specific activity during a specific time frame. 

## Example: Sports Team Members
A person could be said to be a playing member of the sports team only while the team was actively participating in a game, e.g. in a pickup soccer game. Here the Agent would be the team member, the Event would be the game, the Participant Role would be the position the team member played in, and the TemporalExtent would be the length of the game. 

For example, Marshawn Lynch was a Running Back (RB) for the Seattle Seahawks from 2010-2015. Since his typical position was RB regardless of what team he was on, an AgentRole pattern could be used to describe this aspect of his career. However, ParticipantRole can be used to describe his role in specific games played by the Seahawks while he was on the roster, since games are events with a specific temporal extent. 


### Example Schema
![ParticipantRole-Example](../figures/participantRoleExample.png)

### Example Data
```
NFLPlayer: "Marshawn Lynch"
NFLGame: "Seattle Seahawks vs. San Francisco 49ers (Jan. 19, 2014 NFC Championship)"
InGameFieldPosition: "Running Back"
GameDuration: 3hrs 14mins
```

### Example CQs
- Which Seahawks team members played in the last game?
- What position did Marshawn Lynch play in the Seattle vs. 49ers game?
- What games did Marshawn Lynch participate in during the 2010-2011 Seahawks season?    
  
---
_Author: Rachael Ballentine (CS7810 F26)_